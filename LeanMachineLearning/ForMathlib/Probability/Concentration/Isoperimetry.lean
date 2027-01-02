/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.IntegrableExpOfTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Quantile
import LeanMachineLearning.ForMathlib.Probability.Moments.TailMoment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Isoperimetric inequalities and concentration

An isoperimetric inequality says that the `ε`-neighbourhood of every set of measure at least `1 / 2`
has measure at least `1 - α ε`. This is equivalent to the bound `α t` for the probability that a
`1`-Lipschitz function exceeds its median by at least `t`, for any function `α`.

For Gaussian tails `C exp (-t² / (2 c))`, tail bounds about the median and tail bounds about the
mean are equivalent, up to the constants. This holds for every random variable.

## Main results

* `MeasureTheory.forall_measureReal_compl_thickening_le_iff`: isoperimetry and concentration of
  Lipschitz functions about a median.
* `MeasureTheory.measureReal_compl_thickening_add_le`: neighbourhoods of sets of small measure.
* `MeasureTheory.measureReal_compl_thickening_le_of_integral` and
  `MeasureTheory.measureReal_compl_thickening_le_exp_mul`: isoperimetry from concentration about the
  mean and from exponential moments.
* `MeasureTheory.exists_measureReal_integral_add_le_eq_zero_and_thickening`: the distance in these
  bounds cannot be replaced by a smaller one.
* `MeasureTheory.le_integral_add_of_measureReal_le_sub_le` and
  `MeasureTheory.measureReal_integral_add_le_le_of_median`: from a median to the mean.
* `MeasureTheory.le_add_sqrt_of_measureReal_le_sub_le` and
  `MeasureTheory.measureReal_median_add_le_le_of_integral`: from the mean to a median.

## References

* R. van Handel, *Probability in High Dimension*, Problem 4.2.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 7.1--7.3.
* M. Ledoux, *The Concentration of Measure Phenomenon*, AMS (2001), Section 1.3.
-/

open Metric Real Set

public section

namespace MeasureTheory

section Isoperimetry

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- **Isoperimetric inequalities are concentration inequalities.** The complement of the open
`ε`-neighbourhood of every measurable set of measure at least `1 / 2` has measure at most `α ε` for
all `ε > 0`, if and only if every `1`-Lipschitz function is at least `m + t` with probability at
most `α t` for all `t > 0`, whenever it is at most `m` with probability at least `1 / 2`. -/
theorem forall_measureReal_compl_thickening_le_iff [IsFiniteMeasure μ] {α : ℝ → ℝ} :
    (∀ A, MeasurableSet A → 1 / 2 ≤ μ.real A → ∀ ε, 0 < ε → μ.real (thickening ε A)ᶜ ≤ α ε) ↔
      ∀ f : X → ℝ, LipschitzWith 1 f → ∀ m, 1 / 2 ≤ μ.real {x | f x ≤ m} →
        ∀ t, 0 < t → μ.real {x | m + t ≤ f x} ≤ α t := by
  refine ⟨fun h f hf m hm t ht ↦ ?_, fun h A _ hA ε hε ↦ ?_⟩
  · refine (measureReal_mono ?_).trans
      (h _ (measurableSet_le hf.continuous.measurable measurable_const) hm t ht)
    intro x hx hxt
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hxt
    have h1 := (le_abs_self _).trans (hf.dist_le_mul x y)
    simp only [mem_ofPred_eq, NNReal.coe_one, one_mul] at hx hy h1
    linarith
  · have hne : A.Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by norm_num [h0] at hA
    refine (measureReal_mono fun x hx ↦ ?_).trans (h (infDist · A) (lipschitz_infDist_pt A) 0
      (hA.trans (measureReal_mono fun x hx ↦ (infDist_zero_of_mem hx).le)) ε hε)
    simpa [mem_thickening_iff_infDist_lt hne] using hx

/-- **Neighbourhoods of small sets.** Let `α` bound the measure of the complement of the open
`ε`-neighbourhood of every measurable set of measure at least `1 / 2`. If `α s` is smaller than the
measure of a set `B`, then the complement of the `(s + t)`-neighbourhood of `B` has measure at most
`α t`. -/
theorem measureReal_compl_thickening_add_le [IsProbabilityMeasure μ] {α : ℝ → ℝ}
    (h : ∀ A, MeasurableSet A → 1 / 2 ≤ μ.real A → ∀ ε, 0 < ε → μ.real (thickening ε A)ᶜ ≤ α ε)
    {B : Set X} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hB : α s < μ.real B) :
    μ.real (thickening (s + t) B)ᶜ ≤ α t := by
  have hm : MeasurableSet (thickening s B) := isOpen_thickening.measurableSet
  have h1 : 1 / 2 ≤ μ.real (thickening s B) := by
    by_contra! h2
    have h3 : 1 / 2 ≤ μ.real (thickening s B)ᶜ := by
      rw [probReal_compl_eq_one_sub hm]
      linarith
    have h4 : B ⊆ (thickening s (thickening s B)ᶜ)ᶜ := fun x hx hxt ↦ ?_
    · exact hB.not_ge ((measureReal_mono h4).trans (h _ hm.compl h3 s hs))
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hxt
    exact hy (mem_thickening_iff.2 ⟨x, hx, by rwa [dist_comm]⟩)
  refine (measureReal_mono (compl_subset_compl.2 ?_)).trans (h _ hm h1 t ht)
  rw [add_comm]
  exact thickening_thickening_subset t s B

omit [OpensMeasurableSpace X] in
/-- **Concentration about the mean implies an isoperimetric inequality.** If every `1`-Lipschitz
function with values in `[0, r]` is at least `t` above its mean with probability at most `β t`, then
the complement of the `r`-neighbourhood of `A` has measure at most `β (μ A * r)`. -/
theorem measureReal_compl_thickening_le_of_integral [IsProbabilityMeasure μ] {β : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (h : ∀ f : X → ℝ, LipschitzWith 1 f → (∀ x, f x ∈ Icc 0 r) →
      ∀ t, 0 < t → μ.real {x | ∫ y, f y ∂μ + t ≤ f x} ≤ β t)
    {A : Set X} (hA : MeasurableSet A) (hA0 : 0 < μ.real A) :
    μ.real (thickening r A)ᶜ ≤ β (μ.real A * r) := by
  have hne : A.Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by simp [h0] at hA0
  set f : X → ℝ := fun x ↦ min (infDist x A) r
  have hf : LipschitzWith 1 f := (lipschitz_infDist_pt A).min_const r
  have h0 (x : X) : 0 ≤ f x := le_min infDist_nonneg hr.le
  have h1 : ∫ x, f x ∂μ ≤ (1 - μ.real A) * r := by
    rw [← probReal_compl_eq_one_sub hA, ← smul_eq_mul, ← integral_indicator_const r hA.compl]
    refine integral_mono_of_nonneg (ae_of_all _ h0)
      ((integrable_const r).indicator hA.compl) (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ A
    · simp [f, hx, infDist_zero_of_mem hx, hr.le]
    · simp [f, hx]
  refine (measureReal_mono fun x hx ↦ ?_).trans
    (h f hf (fun x ↦ ⟨h0 x, min_le_right _ _⟩) _ (mul_pos hA0 hr))
  have h2 : r ≤ infDist x A := by simpa [mem_thickening_iff_infDist_lt hne] using hx
  simp only [mem_ofPred_eq, f, min_eq_right h2]
  linarith

/-- **The Laplace functional and isoperimetry.** Let `E exp (l (f - E f)) ≤ L` for every
`1`-Lipschitz function `f` with values in `[0, r]`. Then the complement of the `r`-neighbourhood of
every set `A` has measure at most `exp (-l μ(A) r) L`. -/
theorem measureReal_compl_thickening_le_exp_mul [IsProbabilityMeasure μ] {l L r : ℝ} (hl : 0 ≤ l)
    (hr : 0 < r) (h : ∀ f : X → ℝ, LipschitzWith 1 f → (∀ x, f x ∈ Icc 0 r) →
      ∫ x, exp (l * (f x - ∫ y, f y ∂μ)) ∂μ ≤ L) (A : Set X) :
    μ.real (thickening r A)ᶜ ≤ exp (-l * (μ.real A * r)) * L := by
  have hL : 1 ≤ L := by
    simpa using h (fun _ ↦ 0) ((LipschitzWith.const 0).weaken zero_le_one) (by simp [hr.le])
  have hAc : μ.real A ≤ μ.real (closure A) := measureReal_mono subset_closure
  rcases measureReal_nonneg.eq_or_lt with h0 | h0
  · rw [le_antisymm (hAc.trans_eq h0.symm) measureReal_nonneg]
    simpa using measureReal_le_one.trans hL
  rw [← thickening_closure]
  refine (measureReal_compl_thickening_le_of_integral (β := fun t ↦ exp (-l * t) * L) hr
    (fun f hf hfr t _ ↦ ?_) isClosed_closure.measurableSet h0).trans ?_
  swap
  · simp only [neg_mul]
    gcongr
  have hint : Integrable (fun x ↦ exp (l * (f x - ∫ y, f y ∂μ))) μ := by
    refine .of_bound (by have := hf.continuous.measurable; fun_prop)
      (exp (l * (r - ∫ y, f y ∂μ))) (ae_of_all _ fun x ↦ ?_)
    rw [norm_eq_abs, abs_exp]
    gcongr
    exact (hfr x).2
  refine (measureReal_mono fun x hx ↦ ?_).trans
    ((ProbabilityTheory.measure_ge_le_exp_mul_mgf t hl hint).trans
      (mul_le_mul_of_nonneg_left (h f hf hfr) (exp_nonneg _)))
  simp only [mem_ofPred_eq] at hx ⊢
  linarith

end Isoperimetry

/-- **The factor in the previous theorems is necessary.** There is a probability measure on the line
such that no `1`-Lipschitz function exceeds its mean by more than `1 / 2`, but the complement of the
`1 / 2`-neighbourhood of a set of measure `1 / 2` has measure `1 / 2`. So the isoperimetric bound at
the distance `1 / 2` is not at most the deviation bound at `t = 1`. -/
theorem exists_measureReal_integral_add_le_eq_zero_and_thickening :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ f : ℝ → ℝ, LipschitzWith 1 f → ∀ t, 1 / 2 < t →
        μ.real {x | ∫ y, f y ∂μ + t ≤ f x} = 0) ∧
      ∃ A, MeasurableSet A ∧ 1 / 2 ≤ μ.real A ∧ μ.real (thickening (1 / 2) A)ᶜ = 1 / 2 := by
  set μ : Measure ℝ := (2⁻¹ : ENNReal) • Measure.dirac 0 + (2⁻¹ : ENNReal) • Measure.dirac 1
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hr (s : Set ℝ) (hs : MeasurableSet s) :
      μ.real s = (s.indicator 1 0 + s.indicator 1 1 : ℝ) / 2 := by
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;>
      simp [μ, measureReal_def, hs, h0, h1, ENNReal.inv_two_add_inv_two]
  refine ⟨μ, hμ, fun f hf t ht ↦ ?_, {0}, measurableSet_singleton 0, ?_, ?_⟩
  · have hi (x : ℝ) : Integrable f ((2⁻¹ : ENNReal) • Measure.dirac x) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h1 : ∫ y, f y ∂μ = (f 0 + f 1) / 2 := by
      rw [integral_add_measure (hi 0) (hi 1), integral_smul_measure, integral_smul_measure]
      simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
      ring
    have h2 := abs_le.1 (hf.dist_le_mul 0 1)
    norm_num at h2
    rw [hr _ (measurableSet_le measurable_const hf.continuous.measurable), h1,
      indicator_of_notMem, indicator_of_notMem]
    · simp
    · simp only [mem_ofPred_eq, not_le]
      linarith
    · simp only [mem_ofPred_eq, not_le]
      linarith
  · simp [hr]
  · rw [hr _ isOpen_thickening.measurableSet.compl]
    simp [thickening_singleton]
    norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
  {a c m t C : ℝ}

/-- **The mean is not much smaller than a median.** If `X ≤ m - t` has probability at most
`C exp (-t² / (2 c))` for all `t > 0`, then `m ≤ E X + C √(π c / 2)`. The number `m` need not be a
median. -/
theorem le_integral_add_of_measureReal_le_sub_le (hX : Integrable X μ) (hc : 0 < c)
    (h : ∀ t, 0 < t → μ.real {ω | X ω ≤ m - t} ≤ C * exp (-t ^ 2 / (2 * c))) :
    m ≤ ∫ ω, X ω ∂μ + C * √(π * c / 2) := by
  have hpos : Integrable (fun ω ↦ max (m - X ω) 0) μ := ((integrable_const m).sub hX).pos_part
  have hexp : IntegrableOn (fun t ↦ C * exp (-(1 / (2 * c)) * t ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (by positivity)).const_mul C).integrableOn
  have h1 : ∫ ω, max (m - X ω) 0 ∂μ ≤ C * √(π * c / 2) := by
    rw [hpos.integral_eq_integral_meas_le (ae_of_all _ fun ω ↦ le_max_right _ _)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg) hexp
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) ↦ ?_))).trans_eq ?_
    · refine (measureReal_mono fun ω hω ↦ ?_).trans ((h t ht).trans_eq ?_)
      · have := (le_max_iff.1 hω).resolve_right ht.not_ge
        simp only [mem_ofPred_eq]
        linarith
      · ring_nf
    · rw [integral_const_mul, integral_gaussian_Ioi]
      have h2 : π * c / 2 = π / (1 / (2 * c)) / 2 ^ 2 := by
        field
      rw [h2, sqrt_div (x := π / (1 / (2 * c))) (by positivity), sqrt_sq zero_le_two]
  have h2 : m - ∫ ω, X ω ∂μ ≤ ∫ ω, max (m - X ω) 0 ∂μ := by
    have h3 : ∫ ω, (m - X ω) ∂μ = m - ∫ ω, X ω ∂μ := by
      rw [integral_sub (integrable_const _) hX, integral_const, probReal_univ, one_smul]
    rw [← h3]
    exact integral_mono ((integrable_const m).sub hX) hpos fun ω ↦ le_max_left _ _
  linarith

omit [IsProbabilityMeasure μ] in
/-- A random variable with Gaussian tails on both sides of a number `m` is integrable. -/
theorem integrable_of_gaussian_tails [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hc : 0 < c) (hl : ∀ t, 0 < t → μ.real {ω | X ω ≤ m - t} ≤ C * exp (-t ^ 2 / (2 * c)))
    (hu : ∀ t, 0 < t → μ.real {ω | m + t ≤ X ω} ≤ C * exp (-t ^ 2 / (2 * c))) :
    Integrable X μ := by
  obtain ⟨hi, -⟩ := ProbabilityTheory.integral_pow_le_of_measureReal_abs_ge_le (hX.sub_const m)
    (A := 2 * C) (s := 2 * c) (by positivity) (fun t ht ↦ by
      calc μ.real {ω | t ≤ |X ω - m|}
          ≤ μ.real ({ω | X ω ≤ m - t} ∪ {ω | m + t ≤ X ω}) := measureReal_mono fun ω hω ↦ by
            simp only [mem_ofPred_eq] at hω
            rcases le_abs.1 hω with h | h
            · exact Or.inr (by simp only [mem_ofPred_eq]; linarith)
            · exact Or.inl (by simp only [mem_ofPred_eq]; linarith)
        _ ≤ C * exp (-t ^ 2 / (2 * c)) + C * exp (-t ^ 2 / (2 * c)) :=
            (measureReal_union_le _ _).trans (add_le_add (hl t ht) (hu t ht))
        _ = 2 * C * exp (-(t ^ 2 / (2 * c))) := by ring_nf) le_rfl
  have h1 : MemLp (fun ω ↦ X ω - m) 2 μ :=
    (memLp_two_iff_integrable_sq (hX.sub_const m).aestronglyMeasurable).2 hi
  simpa only [Pi.add_def, sub_add_cancel] using
    (h1.integrable one_le_two).add (integrable_const m)

/-- **From a median to the mean.** If `X` has the tail bounds `C exp (-t² / (2 c))` on both sides of
a number `m`, then `X` is at least `E X + t` with probability at most
`exp (π C² / 4) exp (-t² / (8 c))`. -/
theorem measureReal_integral_add_le_le_of_median (hX : AEMeasurable X μ) (hc : 0 < c)
    (hl : ∀ t, 0 < t → μ.real {ω | X ω ≤ m - t} ≤ C * exp (-t ^ 2 / (2 * c)))
    (hu : ∀ t, 0 < t → μ.real {ω | m + t ≤ X ω} ≤ C * exp (-t ^ 2 / (2 * c))) (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω, X ω ∂μ + t ≤ X ω} ≤ exp (C ^ 2 * π / 4) * exp (-t ^ 2 / (8 * c)) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (hu 1 one_pos)) (exp_pos _)
  have hm := le_integral_add_of_measureReal_le_sub_le
    (integrable_of_gaussian_tails hX hc hl hu) hc hl
  set s := C * √(π * c / 2) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s ^ 2 = C ^ 2 * π / 2 * c := by
    rw [hs, mul_pow, sq_sqrt (by positivity)]
    ring
  rw [← exp_add]
  rcases le_or_gt t s with hts | hts
  · refine measureReal_le_one.trans (one_le_exp ?_)
    have : t ^ 2 / (8 * c) ≤ C ^ 2 * π / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ ht hts 2, sq_nonneg s]
    rw [neg_div]
    linarith
  · have hC1 : C ≤ exp (C ^ 2 * π / 6) :=
      (by linarith [add_one_le_exp (C - 1)] : C ≤ exp (C - 1)).trans
        (exp_le_exp.2 (by nlinarith [pi_gt_three, sq_nonneg (C - 2), sq_nonneg C]))
    refine (measureReal_mono ?_).trans ((hu (t - s) (sub_pos.2 hts)).trans ?_)
    · intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      linarith
    · refine (mul_le_mul_of_nonneg_right hC1 (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      have h1 : C ^ 2 * π / 4 + -t ^ 2 / (8 * c) - (C ^ 2 * π / 6 + -(t - s) ^ 2 / (2 * c)) =
          (3 / 8 * (t - 4 / 3 * s) ^ 2 + (C ^ 2 * π / 2 * c - s ^ 2) / 6) / c := by
        field
      rw [hs2, sub_self, zero_div, add_zero] at h1
      have h2 : 0 ≤ 3 / 8 * (t - 4 / 3 * s) ^ 2 / c := by positivity
      linarith

omit [IsProbabilityMeasure μ] in
/-- **The mean is not much larger than a median.** If `X ≤ m` has probability at least `1 / 2`, and
`X ≤ a - t` has probability at most `C exp (-t² / (2 c))` for all `t > 0`, then
`a ≤ m + √(2 c log (2 C))`. The number `a` need not be the mean. -/
theorem le_add_sqrt_of_measureReal_le_sub_le (hc : 0 < c) (hm : 1 / 2 ≤ μ.real {ω | X ω ≤ m})
    (h : ∀ t, 0 < t → μ.real {ω | X ω ≤ a - t} ≤ C * exp (-t ^ 2 / (2 * c))) :
    a ≤ m + √(2 * c * log (2 * C)) := by
  rcases le_or_gt a m with ham | ham
  · linarith [sqrt_nonneg (2 * c * log (2 * C))]
  have h1 := hm.trans (by simpa only [sub_sub_cancel] using h (a - m) (sub_pos.2 ham))
  rw [← sub_le_iff_le_add', mul_comm 2 C]
  simpa only [div_div_eq_mul_div, div_one] using
    le_sqrt_two_mul_log_of_le_mul_exp hc one_half_pos h1

/-- **From the mean to a median.** If `X ≤ m` has probability at least `1 / 2`, and `X` has the tail
bounds `C exp (-t² / (2 c))` on both sides of a number `a`, for example of its mean, then `X` is at
least `m + t` with probability at most `2 C exp (-t² / (8 c))`. -/
theorem measureReal_median_add_le_le_of_integral (hc : 0 < c)
    (hm : 1 / 2 ≤ μ.real {ω | X ω ≤ m})
    (hl : ∀ t, 0 < t → μ.real {ω | X ω ≤ a - t} ≤ C * exp (-t ^ 2 / (2 * c)))
    (hu : ∀ t, 0 < t → μ.real {ω | a + t ≤ X ω} ≤ C * exp (-t ^ 2 / (2 * c))) (ht : 0 < t) :
    μ.real {ω | m + t ≤ X ω} ≤ 2 * C * exp (-t ^ 2 / (8 * c)) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (hu 1 one_pos)) (exp_pos _)
  have ham := le_add_sqrt_of_measureReal_le_sub_le hc hm hl
  set b := √(2 * c * log (2 * C)) with hb
  rcases le_or_gt (2 * b) t with hbt | hbt
  · refine (measureReal_mono ?_).trans ((hu (t / 2) (half_pos ht)).trans ?_)
    · intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      linarith
    · rw [show -(t / 2) ^ 2 / (2 * c) = -t ^ 2 / (8 * c) by field]
      nlinarith [mul_nonneg hC (exp_pos (-t ^ 2 / (8 * c))).le]
  · have hlog : 0 < 2 * c * log (2 * C) := sqrt_pos.1 (by linarith)
    have hC0 : 0 < 2 * C := by
      refine lt_of_le_of_ne (by positivity) fun h0 ↦ ?_
      rw [← h0, log_zero, mul_zero] at hlog
      exact lt_irrefl _ hlog
    refine measureReal_le_one.trans ?_
    have h1 : t ^ 2 / (8 * c) ≤ log (2 * C) := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ ht.le hbt.le 2
      rw [mul_pow, hb, sq_sqrt hlog.le] at this
      linarith
    calc (1 : ℝ) = 2 * C * exp (-log (2 * C)) := by
          rw [exp_neg, exp_log hC0, mul_inv_cancel₀ hC0.ne']
      _ ≤ _ := by
          rw [neg_div]
          gcongr

end MeasureTheory
