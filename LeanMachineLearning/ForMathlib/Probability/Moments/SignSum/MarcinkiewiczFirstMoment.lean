/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.Normed.Module.GaussianSum.CentralLimit
import TauCeti.Analysis.Normed.Module.RademacherSum.Sharp

/-!
# Marcinkiewicz' inequality for the first moment

Let `Y i` be independent centered variables with values in a Hilbert space. Then
`E (∑ ‖Y i‖²)^{1/2} ≤ √2 E ‖∑ ε i Y i‖ ≤ 2 √2 E ‖∑ Y i‖` for independent fair signs `ε i`. The first
inequality is Szarek's inequality at a fixed value of the variables, and holds without
independence. The second is true in every Banach space and for all moments of order at least one,
because a partial sum of independent centered variables has at most the norm of the whole sum.

## Main results

* `ProbabilityTheory.IndepFun.eLpNorm_le_eLpNorm_add_of_integral_eq_zero`: adding an independent
  centered variable does not decrease the norm.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_units_smul_le`: the effect of signs on the norm of a sum.
* `ProbabilityTheory.integral_norm_toLp_two_le`: the square function and random signs.
* `ProbabilityTheory.integral_norm_toLp_two_le_of_iIndepFun`: Marcinkiewicz' inequality.
* `ProbabilityTheory.expect_norm_sum_units_smul_eq_one_and_sum_eq_zero`: the mean zero is necessary.
* `ProbabilityTheory.iIndepFun.eLpNorm_two_sum_smul_gaussianReal_le`: Szarek's inequality for
  Gaussian sums.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 5.9 and 5.17.
-/

public section

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace ProbabilityTheory

section Banach

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Adding an independent centered variable does not decrease the norm:**
`‖X‖_p ≤ ‖X + Y‖_p` for `p ≥ 1`, if `Y` is independent of `X` and has mean zero. The proof is that
`X` is the conditional expectation of `X + Y` given `X`. For a symmetric variable `Y` in place of a
centered one, integrability is not necessary, see
`ProbabilityTheory.IndepFun.eLpNorm_le_eLpNorm_add` in Tau Ceti. -/
theorem IndepFun.eLpNorm_le_eLpNorm_add_of_integral_eq_zero {X Y : Ω → E}
    (h : IndepFun X Y μ) (hX : Integrable X μ) (hY : Integrable Y μ)
    (h0 : ∫ ω, Y ω ∂μ = 0) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm X p μ ≤ eLpNorm (X + Y) p μ := by
  obtain ⟨X', hX', hXX'⟩ := hX.1
  obtain ⟨Y', hY', hYY'⟩ := hY.1
  have h' : IndepFun X' Y' μ := h.congr hXX' hYY'
  have hm : MeasurableSpace.comap X' inferInstance ≤ mΩ := hX'.measurable.comap_le
  have h1 : StronglyMeasurable[MeasurableSpace.comap X' inferInstance] X' :=
    stronglyMeasurable_iff_measurable_separable.2
      ⟨comap_measurable X', hX'.isSeparable_range⟩
  have h2 : μ[X' + Y' | MeasurableSpace.comap X' inferInstance] =ᵐ[μ] X' := by
    have h3 := condExp_indep_eq hY'.measurable.comap_le hm
      (stronglyMeasurable_iff_measurable_separable.2
        ⟨comap_measurable Y', hY'.isSeparable_range⟩) h'.symm
    have h4 := condExp_add (hX.congr hXX') (hY.congr hYY') (MeasurableSpace.comap X' inferInstance)
    rw [condExp_of_stronglyMeasurable hm h1 (hX.congr hXX')] at h4
    filter_upwards [h3, h4] with ω h5 h6
    have h7 := (integral_congr_ae hYY').symm.trans h0
    simp only [h6, Pi.add_apply, h5, h7, add_zero]
  calc eLpNorm X p μ = eLpNorm (μ[X' + Y' | MeasurableSpace.comap X' inferInstance]) p μ :=
        eLpNorm_congr_ae (hXX'.trans h2.symm)
    _ ≤ eLpNorm (X' + Y') p μ := eLpNorm_condExp_le_eLpNorm _ hp
    _ = eLpNorm (X + Y) p μ := eLpNorm_congr_ae (hXX'.add hYY').symm

variable [Fintype ι] [MeasurableAdd₂ E] {Y : ι → Ω → E}

/-- A partial sum of independent centered variables has at most the norm of the whole sum. -/
theorem iIndepFun.eLpNorm_sum_subset_le (h : iIndepFun Y μ) (hY : ∀ i, Integrable (Y i) μ)
    (h0 : ∀ i, ∫ ω, Y i ω ∂μ = 0) (s : Finset ι) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, Y i ω) p μ ≤ eLpNorm (fun ω ↦ ∑ i, Y i ω) p μ := by
  classical
  have h1 : IndepFun (fun ω ↦ ∑ i ∈ s, Y i ω) (fun ω ↦ ∑ i ∈ sᶜ, Y i ω) μ := by
    have h2 := (h.indepFun_finset₀ s sᶜ disjoint_compl_right fun i ↦ (hY i).aemeasurable).comp
      (φ := fun y : s → E ↦ ∑ i, y i) (ψ := fun y : (sᶜ : Finset ι) → E ↦ ∑ i, y i)
      (by fun_prop) (by fun_prop)
    have h3 (t : Finset ι) (ω : Ω) : ∑ i : t, Y i ω = ∑ i ∈ t, Y i ω :=
      sum_coe_sort t fun i ↦ Y i ω
    simpa only [Function.comp_def, h3] using h2
  refine (h1.eLpNorm_le_eLpNorm_add_of_integral_eq_zero (integrable_finsetSum _ fun i _ ↦ hY i)
    (integrable_finsetSum _ fun i _ ↦ hY i) ?_ hp).trans_eq ?_
  · rw [integral_finsetSum _ fun i _ ↦ hY i, sum_eq_zero fun i _ ↦ h0 i]
  · congr 1 with ω
    exact sum_add_sum_compl s fun i ↦ Y i ω

/-- **Signs in a sum of independent centered variables** change the norm at most by the factor `2`:
the sum with signs is the difference of two partial sums. -/
theorem iIndepFun.eLpNorm_sum_units_smul_le (h : iIndepFun Y μ) (hY : ∀ i, Integrable (Y i) μ)
    (h0 : ∀ i, ∫ ω, Y i ω ∂μ = 0) (ε : ι → ℤˣ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, ε i • Y i ω) p μ ≤ 2 * eLpNorm (fun ω ↦ ∑ i, Y i ω) p μ := by
  classical
  have h1 : (fun ω ↦ ∑ i, ε i • Y i ω) =
      (fun ω ↦ ∑ i with ε i = 1, Y i ω) - fun ω ↦ ∑ i with ¬ε i = 1, Y i ω := by
    ext ω
    rw [Pi.sub_apply, ← sum_filter_add_sum_filter_not univ (fun i ↦ ε i = 1),
      sub_eq_add_neg, ← sum_neg_distrib]
    congr 1 <;> refine sum_congr rfl fun i hi ↦ ?_
    · simp [(mem_filter.1 hi).2]
    · simp [(Int.units_eq_one_or (ε i)).resolve_left (mem_filter.1 hi).2]
  rw [h1, two_mul]
  exact (eLpNorm_sub_le hp).trans
    (add_le_add (h.eLpNorm_sum_subset_le hY h0 _ hp) (h.eLpNorm_sum_subset_le hY h0 _ hp))

/-- The first moment of a sum of independent centered variables with signs. -/
theorem iIndepFun.integral_norm_sum_units_smul_le (h : iIndepFun Y μ)
    (hY : ∀ i, Integrable (Y i) μ) (h0 : ∀ i, ∫ ω, Y i ω ∂μ = 0) (ε : ι → ℤˣ) :
    ∫ ω, ‖∑ i, ε i • Y i ω‖ ∂μ ≤ 2 * ∫ ω, ‖∑ i, Y i ω‖ ∂μ := by
  have h1 : Integrable (fun ω ↦ ∑ i, Y i ω) μ := integrable_finsetSum _ fun i _ ↦ hY i
  have h2 : Integrable (fun ω ↦ ∑ i, ε i • Y i ω) μ :=
    integrable_finsetSum _ fun i _ ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hY i]
  have h3 := h.eLpNorm_sum_units_smul_le hY h0 ε le_rfl
  rw [eLpNorm_one_eq_lintegral_eNorm h2.1, eLpNorm_one_eq_lintegral_eNorm h1.1] at h3
  rw [integral_norm_eq_lintegral_eNorm h2.1, integral_norm_eq_lintegral_eNorm h1.1]
  simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) h1.2.ne) h3
end Banach

section Hilbert

variable {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Y : ι → Ω → H}

/-- **Szarek's inequality** for vectors of a Hilbert space: `(∑ ‖y i‖²)^{1/2} ≤ √2 E ‖∑ ε i y i‖`.
-/
theorem norm_toLp_two_le_sqrt_two_mul_expect (y : ι → H) :
    ‖WithLp.toLp 2 y‖ ≤ √2 * 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ := by
  have h := TauCeti.rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment_one y
  rw [TauCeti.rademacherSecondMoment_eq_norm_toLp_two ℝ, TauCeti.rademacherMoment_def] at h
  simpa using h

/-- **The square function and random signs:** `E (∑ ‖Y i‖²)^{1/2} ≤ √2 E ‖∑ ε i Y i‖`. The variables
need not be independent or centered. -/
theorem integral_norm_toLp_two_le (hY : ∀ i, Integrable (Y i) μ) :
    ∫ ω, ‖WithLp.toLp 2 fun i ↦ Y i ω‖ ∂μ ≤
      √2 * 𝔼 ε : ι → ℤˣ, ∫ ω, ‖∑ i, ε i • Y i ω‖ ∂μ := by
  have hi (ε : ι → ℤˣ) : Integrable (fun ω ↦ ‖∑ i, ε i • Y i ω‖) μ :=
    (integrable_finsetSum _ fun i _ ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hY i]).norm
  have h1 : ∫ ω, √2 * 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • Y i ω‖ ∂μ =
      √2 * 𝔼 ε : ι → ℤˣ, ∫ ω, ‖∑ i, ε i • Y i ω‖ ∂μ := by
    simp only [expect_eq_sum_div_card, integral_const_mul, integral_div]
    rw [integral_finsetSum _ fun ε _ ↦ hi ε]
  rw [← h1]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) ?_
    (.of_forall fun ω ↦ norm_toLp_two_le_sqrt_two_mul_expect _)
  simp only [expect_eq_sum_div_card]
  exact ((integrable_finsetSum _ fun ε _ ↦ hi ε).div_const _).const_mul _

omit [DecidableEq ι] in
/-- **Marcinkiewicz' inequality for the first moment:** for independent centered variables,
`E (∑ ‖Y i‖²)^{1/2} ≤ 2 √2 E ‖∑ Y i‖`. -/
theorem integral_norm_toLp_two_le_of_iIndepFun [IsProbabilityMeasure μ] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [MeasurableAdd₂ H] (h : iIndepFun Y μ)
    (hY : ∀ i, Integrable (Y i) μ) (h0 : ∀ i, ∫ ω, Y i ω ∂μ = 0) :
    ∫ ω, ‖WithLp.toLp 2 fun i ↦ Y i ω‖ ∂μ ≤ 2 * √2 * ∫ ω, ‖∑ i, Y i ω‖ ∂μ := by
  classical
  refine (integral_norm_toLp_two_le hY).trans ?_
  rw [mul_comm 2, mul_assoc]
  gcongr
  exact expect_le univ_nonempty fun ε _ ↦ h.integral_norm_sum_units_smul_le hY h0 ε

/-- Marcinkiewicz' inequality needs centered variables: for the constants `1` and `-1` the sum with
random signs has the first moment `1`, but the sum is `0`. -/
theorem expect_norm_sum_units_smul_eq_one_and_sum_eq_zero :
    𝔼 ε : Fin 2 → ℤˣ, ‖∑ i, ε i • (![1, -1] : Fin 2 → ℝ) i‖ = 1 ∧
      ∑ i, (![1, -1] : Fin 2 → ℝ) i = 0 := by
  refine ⟨?_, by simp⟩
  rw [expect_eq_sum_div_card, ← (finTwoArrowEquiv ℤˣ).symm.sum_comp, Fintype.sum_prod_type]
  simp [Units.smul_def, UnitsInt.univ]
  norm_num
end Hilbert

/-- **Szarek's inequality for Gaussian sums:** `(E ‖∑ g i x i‖²)^{1/2} ≤ √2 E ‖∑ g i x i‖` for
independent standard normal variables `g i` and vectors `x i` of a normed space. -/
theorem iIndepFun.eLpNorm_two_sum_smul_gaussianReal_le {Ω ι E : Type*} [MeasurableSpace Ω]
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {g : ι → Ω → ℝ}
    (hi : iIndepFun g μ) (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, g i ω • x i) 2 μ ≤
      ENNReal.ofReal √2 * eLpNorm (fun ω ↦ ∑ i, g i ω • x i) 1 μ := by
  simpa using hi.eLpNorm_sum_smul_gaussianReal_le_mul_of_rademacherMoment_le hg (q := 2) one_pos
    (fun n y ↦ by
      rw [TauCeti.rademacherMoment_two]
      exact TauCeti.rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment_one y) x

end ProbabilityTheory
