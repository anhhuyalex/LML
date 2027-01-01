/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# The entropy of a mixture for another reference measure

Let an observation `y` have the density `M y * g y ξ` with respect to a measure `ν`, given a hidden
variable `ξ`, where `0 ≤ g ≤ 1`. So the function `M` is a common bound for the densities. With
respect to the measure `M ν` the observation has the density `g`. The integral of `G * log G` for
the mixture `G` over `ξ` changes by the mean of `log M`. If `M` is integrable, then the new
reference measure is finite and the new densities are at most one. So a statement for a finite
reference measure and bounded densities extends to all densities with an integrable envelope.

## Main results

* `MeasureTheory.integrable_mixture_mul_log_of_le`: the integrability of `G * log G`.
* `MeasureTheory.integral_mixture_mul_log_eq_withDensity_add`: one observation.
* `MeasureTheory.integral_pi_mixture_mul_log_eq_withDensity_add`: finitely many observations, which
  are independent given `ξ`. The correction is a sum over the observations.

## References

* No source found for these statements. They are the chain rule for densities.
-/

public section

open Real
open Set (Icc)
open Finset (univ)

namespace MeasureTheory

variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]

/-- The integrand `G * log G` of a mixture `G` of densities with an envelope, as a sum of two
integrable functions. -/
private theorem mixture_mul_log_eq_add {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {M : Y → ℝ} {g : Y → Ξ → ℝ} (hM : Integrable M ν)
    (hML : Integrable (fun y => M y * log (M y)) ν) (hgm : Measurable (Function.uncurry g))
    (hg : ∀ y ξ, g y ξ ∈ Icc 0 1) :
    (∀ y, (∫ ξ, M y * g y ξ ∂μ) * log (∫ ξ, M y * g y ξ ∂μ) =
      M y * ((∫ ξ, g y ξ ∂μ) * log (∫ ξ, g y ξ ∂μ)) + M y * log (M y) * ∫ ξ, g y ξ ∂μ) ∧
    Integrable (fun y => M y * ((∫ ξ, g y ξ ∂μ) * log (∫ ξ, g y ξ ∂μ))) ν ∧
    Integrable (fun y => M y * log (M y) * ∫ ξ, g y ξ ∂μ) ν := by
  have hGm : Measurable fun y => ∫ ξ, g y ξ ∂μ := hgm.integral_prod_right'
  have hG (y : Y) : |∫ ξ, g y ξ ∂μ| ≤ 1 := by
    rw [← norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ξ => g y ξ) (C := 1)
      (.of_forall fun ξ => (norm_of_nonneg (hg y ξ).1).trans_le (hg y ξ).2)
    rwa [probReal_univ, mul_one] at h
  have h1 (y : Y) : (∫ ξ, M y * g y ξ ∂μ) * log (∫ ξ, M y * g y ξ ∂μ) =
      M y * ((∫ ξ, g y ξ ∂μ) * log (∫ ξ, g y ξ ∂μ)) + M y * log (M y) * ∫ ξ, g y ξ ∂μ := by
    rw [integral_const_mul]
    rcases eq_or_ne (M y) 0 with h | h
    · simp [h]
    rcases eq_or_ne (∫ ξ, g y ξ ∂μ) 0 with h' | h'
    · simp [h']
    rw [log_mul h h']
    ring
  have h2 : Integrable (fun y => M y * ((∫ ξ, g y ξ ∂μ) * log (∫ ξ, g y ξ ∂μ))) ν := by
    refine hM.mul_bdd (c := 2) (hGm.mul hGm.log).aestronglyMeasurable (.of_forall fun y => ?_)
    refine (Real.abs_mul_log_le_one_add_sq _).trans ?_
    linarith [(sq_le_one_iff_abs_le_one _).2 (hG y)]
  have h3 : Integrable (fun y => M y * log (M y) * ∫ ξ, g y ξ ∂μ) ν :=
    hML.mul_bdd (c := 1) hGm.aestronglyMeasurable (.of_forall hG)
  exact ⟨h1, h2, h3⟩

/-- **The integrand `G * log G` of a mixture is integrable** if the densities `f · ξ` have an
envelope `M` such that `M` and `M * log M` are integrable. -/
theorem integrable_mixture_mul_log_of_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {M : Y → ℝ} {f : Y → Ξ → ℝ} (hMm : Measurable M) (hM : Integrable M ν)
    (hML : Integrable (fun y => M y * log (M y)) ν) (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y ξ, f y ξ ∈ Icc 0 (M y)) :
    Integrable (fun y => (∫ ξ, f y ξ ∂μ) * log (∫ ξ, f y ξ ∂μ)) ν := by
  have h (y : Y) (ξ : Ξ) : M y * (f y ξ / M y) = f y ξ :=
    mul_div_cancel_of_imp' fun h0 => le_antisymm ((hf y ξ).2.trans_eq h0) (hf y ξ).1
  obtain ⟨h1, h2, h3⟩ := mixture_mul_log_eq_add (μ := μ) (g := fun y ξ => f y ξ / M y) hM hML
    (hfm.div (hMm.comp measurable_fst)) fun y ξ =>
      ⟨div_nonneg (hf y ξ).1 ((hf y ξ).1.trans (hf y ξ).2),
        div_le_one_of_le₀ (hf y ξ).2 ((hf y ξ).1.trans (hf y ξ).2)⟩
  simp only [h] at h1
  exact (h2.add h3).congr (.of_forall fun y => (h1 y).symm)

/-- **Change of the reference measure for one observation.** Let `M ≥ 0` be such that `M` and
`M * log M` are integrable with respect to `ν`, and let `0 ≤ g ≤ 1`. The observation has the density
`M y * g y ξ` given the hidden variable `ξ`. The integral of `G * log G` for the mixture `G` is the
one for the reference measure `M ν` and the density `g`, plus the mean of `log M`. -/
theorem integral_mixture_mul_log_eq_withDensity_add {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] {M : Y → ℝ} {g : Y → Ξ → ℝ} (hM0 : ∀ y, 0 ≤ M y)
    (hM : Integrable M ν) (hML : Integrable (fun y => M y * log (M y)) ν)
    (hgm : Measurable (Function.uncurry g)) (hg : ∀ y ξ, g y ξ ∈ Icc 0 1) :
    ∫ y, (∫ ξ, M y * g y ξ ∂μ) * log (∫ ξ, M y * g y ξ ∂μ) ∂ν =
      ∫ y, (∫ ξ, g y ξ ∂μ) * log (∫ ξ, g y ξ ∂μ)
          ∂(ν.withDensity fun y => ENNReal.ofReal (M y)) +
        ∫ ξ, ∫ y, M y * g y ξ * log (M y) ∂ν ∂μ := by
  obtain ⟨h1, h2, h3⟩ := mixture_mul_log_eq_add (μ := μ) hM hML hgm hg
  have h4 : Integrable (Function.uncurry fun y ξ => M y * g y ξ * log (M y)) (ν.prod μ) := by
    have h := (hML.comp_fst μ).mul_bdd (c := 1) hgm.aestronglyMeasurable
      (.of_forall fun p => (norm_of_nonneg (hg p.1 p.2).1).trans_le (hg p.1 p.2).2)
    exact h.congr (.of_forall fun p => mul_right_comm _ _ _)
  simp only [h1]
  rw [integral_add h2 h3, ← integral_integral_swap h4,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hM.aemeasurable (.of_forall hM0)]
  simp only [← integral_const_mul, mul_right_comm, smul_eq_mul]

variable {κ : Type*} [Fintype κ] {E : κ → Type*} [∀ k, MeasurableSpace (E k)]
  {ρ : ∀ k, Measure (E k)} [∀ k, SigmaFinite (ρ k)]

/-- A product times the logarithm of a product of numbers that vanish only together with a factor
of the first product. -/
private theorem prod_mul_log_prod_eq_sum [DecidableEq κ] {a b : κ → ℝ}
    (h : ∀ k, b k = 0 → a k = 0) :
    (∏ k, a k) * log (∏ k, b k) = ∑ k, a k * log (b k) * ∏ j ∈ univ.erase k, a j := by
  rcases em (∃ k, b k = 0) with ⟨i, hi⟩ | h0
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) (h i hi), zero_mul, eq_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mul_right_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      Finset.prod_eq_zero (Finset.mem_univ i) (h i hi), zero_mul]
  · rw [log_prod fun k _ hk => h0 ⟨k, hk⟩, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_right_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ k)]

/-- **Change of the reference measure for independent observations.** Given the hidden variable `ξ`,
the observations `y k` are independent with the densities `M k y * g k y ξ` with respect to `ρ k`,
where `0 ≤ g k ≤ 1`, and where `M k ≥ 0` and `M k * log (M k)` are integrable. The integral of
`G * log G` for the mixture `G` is the one for the reference measures `M k ρ k` and the densities
`g k`, plus the sum of the means of `log (M k)`. -/
theorem integral_pi_mixture_mul_log_eq_withDensity_add {M : ∀ k, E k → ℝ}
    {g : ∀ k, E k → Ξ → ℝ} (hMm : ∀ k, Measurable (M k)) (hM0 : ∀ k y, 0 ≤ M k y)
    (hM : ∀ k, Integrable (M k) (ρ k))
    (hML : ∀ k, Integrable (fun y => M k y * log (M k y)) (ρ k))
    (hgm : ∀ k, Measurable (Function.uncurry (g k))) (hg : ∀ k y ξ, g k y ξ ∈ Icc 0 1)
    (hg1 : ∀ k ξ, ∫ y, M k y * g k y ξ ∂ρ k = 1) :
    ∫ y : (∀ k, E k), (∫ ξ, ∏ k, M k (y k) * g k (y k) ξ ∂μ) *
        log (∫ ξ, ∏ k, M k (y k) * g k (y k) ξ ∂μ) ∂Measure.pi ρ =
      ∫ y : (∀ k, E k), (∫ ξ, ∏ k, g k (y k) ξ ∂μ) * log (∫ ξ, ∏ k, g k (y k) ξ ∂μ)
          ∂Measure.pi (fun k => (ρ k).withDensity fun y => ENNReal.ofReal (M k y)) +
        ∑ k, ∫ ξ, ∫ y, M k y * g k y ξ * log (M k y) ∂ρ k ∂μ := by
  classical
  have hint (k : κ) (ξ : Ξ) : Integrable (fun y => M k y * g k y ξ) (ρ k) :=
    .of_integral_ne_zero ((hg1 k ξ).trans_ne one_ne_zero)
  have hintL (k : κ) (ξ : Ξ) : Integrable (fun y => M k y * g k y ξ * log (M k y)) (ρ k) := by
    have h := (hML k).mul_bdd (c := 1) (g := fun y => g k y ξ)
      ((hgm k).comp measurable_prodMk_right).aestronglyMeasurable
      (.of_forall fun y => (norm_of_nonneg (hg k y ξ).1).trans_le (hg k y ξ).2)
    exact h.congr (.of_forall fun y => mul_right_comm _ _ _)
  have hPM : Integrable (fun y : ∀ k, E k => ∏ k, M k (y k)) (Measure.pi ρ) :=
    .fintype_prod_dep hM
  have hPL : Integrable (fun y : ∀ k, E k => (∏ k, M k (y k)) * log (∏ k, M k (y k)))
      (Measure.pi ρ) := by
    simp only [fun y : ∀ k, E k => prod_mul_log_prod_eq_sum
      (a := fun k => M k (y k)) (b := fun k => M k (y k)) fun _ h => h]
    exact integrable_finsetSum _ fun k _ =>
      (integrable_and_integral_mul_prod_erase k (hML k) fun j _ => hM j).1
  have hfin (k : κ) : IsFiniteMeasure ((ρ k).withDensity fun y => ENNReal.ofReal (M k y)) :=
    isFiniteMeasure_withDensity_ofReal (hM k).2
  have h1 := integral_mixture_mul_log_eq_withDensity_add (μ := μ) (ν := Measure.pi ρ)
    (M := fun y => ∏ k, M k (y k)) (g := fun y ξ => ∏ k, g k (y k) ξ)
    (fun y => Finset.prod_nonneg fun k _ => hM0 k _) hPM hPL
    (Finset.measurable_fun_prod _ fun k _ =>
      (hgm k).comp (f := fun p : (∀ k, E k) × Ξ => (p.1 k, p.2)) (by fun_prop))
    fun y ξ => ⟨Finset.prod_nonneg fun k _ => (hg k _ _).1,
      Finset.prod_le_one₀ (fun k _ => (hg k _ _).1) fun k _ => (hg k _ _).2⟩
  have h2 (ξ : Ξ) : ∫ y : (∀ k, E k), (∏ k, M k (y k)) * (∏ k, g k (y k) ξ) *
      log (∏ k, M k (y k)) ∂Measure.pi ρ = ∑ k, ∫ y, M k y * g k y ξ * log (M k y) ∂ρ k := by
    have h (k : κ) := integrable_and_integral_mul_prod_erase (f := fun j y => M j y * g j y ξ) k
      (hintL k ξ) fun j _ => hint j ξ
    simp only [← Finset.prod_mul_distrib, fun y : ∀ k, E k => prod_mul_log_prod_eq_sum
      (a := fun k => M k (y k) * g k (y k) ξ) (b := fun k => M k (y k))
      fun k h => by rw [h, zero_mul]]
    rw [integral_finsetSum _ fun k _ => (h k).1]
    exact Finset.sum_congr rfl fun k _ => by simp [(h k).2, hg1]
  have h3 (k : κ) : Integrable (fun ξ => ∫ y, M k y * g k y ξ * log (M k y) ∂ρ k) μ := by
    have h := ((hML k).comp_fst μ).mul_bdd (c := 1) (hgm k).aestronglyMeasurable
      (.of_forall fun p => (norm_of_nonneg (hg k p.1 p.2).1).trans_le (hg k p.1 p.2).2)
    have h' : Integrable (Function.uncurry fun y ξ => M k y * g k y ξ * log (M k y))
        ((ρ k).prod μ) := h.congr (.of_forall fun p => mul_right_comm _ _ _)
    exact h'.integral_prod_right
  simp only [← Finset.prod_mul_distrib] at h1 h2
  rw [h1, TauCeti.pi_withDensity ρ fun k => (hMm k).ennreal_ofReal]
  simp only [h2, ENNReal.ofReal_prod_of_nonneg fun k _ => hM0 k _]
  rw [integral_finsetSum _ fun k _ => h3 k]

end MeasureTheory
