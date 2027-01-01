/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.SpecialFunctions.Log.Bennett
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Analysis.Normed.Module.CountableNormingSupremum
import LeanMachineLearning.ForMathlib.Probability.Concentration.BoundedProcessTails
import LeanMachineLearning.ForMathlib.Probability.Concentration.Bousquet
import LeanMachineLearning.ForMathlib.Probability.Concentration.SupremumVariance

/-!
# Bousquet's inequality and the variance for the norm of a sum of random vectors

The norm of a vector in a separable normed space is the supremum of countably many continuous linear
functionals of norm at most `1`. So Bousquet's inequality applies to the norm of a sum of
independent bounded centered vectors, which need not have the same law. The variance
factor has the largest variance of a functional of the sum, and not the second moment of its norm.

In Bousquet's inequality for different laws this variance is replaced by `n` times the largest
variance for one summand. The inequalities of Klein and Rio have the variance of the sum itself.
They have larger constants for the upper tail, and they also bound the lower tail.

## Main results

* `ProbabilityTheory.variance_norm_sum_pi_le_add`: the variance.
* `ProbabilityTheory.measureReal_integral_add_le_norm_sum_le_bennett`: the tail in Bennett's form.
* `ProbabilityTheory.hasSubgammaMGF_norm_sum_sub_integral`: the exponential moments in Bernstein's
  form.
* `ProbabilityTheory.variance_norm_sum_pi_le_add_two_mul`,
  `ProbabilityTheory.measureReal_integral_add_le_norm_sum_le`,
  `ProbabilityTheory.measureReal_norm_sum_le_integral_sub_le`: the variance and both tails, with the
  largest variance of a functional of the sum.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 11.10, 12.5, 12.9 and 12.10, Section 12.6.
-/

public section

open MeasureTheory Set TauCeti
open scoped NNReal

namespace ProbabilityTheory

variable {ι E : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
  {P : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (P i)] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [Fintype ι] [∀ i, IsProbabilityMeasure (P i)] [SecondCountableTopology E] in
/-- The properties of a family of functionals of norm at most `1`, evaluated at bounded vectors. -/
private theorem measurable_and_ae_apply_le {X : ∀ i, β i → E} (hX : ∀ i, Measurable (X i)) {b : ℝ}
    (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) {D : Set (StrongDual ℝ E)} (hD : ∀ φ ∈ D, ‖φ‖ ≤ 1) :
    (∀ (φ : D) i, Measurable fun x ↦ φ.val (X i x)) ∧
      (∀ i, ∀ᵐ x ∂P i, ∀ φ : D, φ.val (X i x) ≤ b) ∧
        ∀ (φ : D) i, ∀ᵐ x ∂P i, ‖φ.val (X i x)‖ ≤ b := by
  have h (φ : D) (i : ι) (x : β i) (hx : ‖X i x‖ ≤ b) : ‖φ.val (X i x)‖ ≤ b := by
    simpa using (φ.val.le_of_opNorm_le (hD φ φ.property) (X i x)).trans (by simpa using hx)
  exact ⟨fun φ i ↦ φ.val.continuous.measurable.comp (hX i),
    fun i ↦ (hle i).mono fun x hx φ ↦ (Real.le_norm_self _).trans (h φ i x hx),
    fun φ i ↦ (hle i).mono (h φ i)⟩

/-- **The variance of the norm of a sum of independent vectors**, which need not have the same law.
For `n` centered vectors `X i` let `‖X i‖ ≤ b`, and let `𝔼 (φ (X i)) ^ 2 ≤ v i` for all functionals
`φ` of norm at most `1`. If `m` is the mean of `Z = ‖∑ i, X i‖`, then the variance of `Z` is at most
`(2 b - m / n) m + ∑ i, v i`. -/
theorem variance_norm_sum_pi_le_add {X : ∀ i, β i → E} (hX : ∀ i, Measurable (X i))
    (h0 : ∀ i, ∀ φ : StrongDual ℝ E, ∫ x, φ (X i x) ∂P i = 0) {b : ℝ} (hb : 0 ≤ b)
    (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) {v : ι → ℝ}
    (hv : ∀ i, ∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 → ∫ x, φ (X i x) ^ 2 ∂P i ≤ v i) :
    Var[fun x ↦ ‖∑ i, X i (x i)‖; Measure.pi P] ≤
      (2 * b - (∫ x, ‖∑ i, X i (x i)‖ ∂Measure.pi P) / Fintype.card ι) *
        ∫ x, ‖∑ i, X i (x i)‖ ∂Measure.pi P + ∑ i, v i := by
  obtain ⟨D, hDc, hne, hD, hlub⟩ := NormedSpace.exists_countable_isLUB_apply_eq_norm E
  have := hDc.to_subtype
  have := hne.to_subtype
  obtain ⟨hm, hbd, hbd'⟩ := measurable_and_ae_apply_le hX hle hD
  have h := (memLp_and_variance_iSup_sum_pi_le (P := P) (f := fun (φ : D) i x ↦ φ.val (X i x)) hm hb
    hbd
    (fun φ i ↦ .of_bound (hm φ i).aestronglyMeasurable b (hbd' φ i))
    (fun φ i ↦ (h0 i _).ge) fun φ i ↦ hv i _ (hD _ φ.property)).2
  simpa only [← map_sum, (hlub _).iSup_eq] using h

/-- **Bousquet's inequality in Bennett's form for the norm of a sum of independent vectors**, which
need not have the same law. For `n` centered vectors `X i` let `‖X i‖ ≤ b`, and let `v` be a bound
for the numbers `n 𝔼 (φ (X i)) ^ 2`, for all `i` and all functionals `φ` of norm at most `1`. Let
`m` be the mean of `‖∑ i, X i‖` and `w = v + 2 b m`. Then the norm is at least `m + t` with
probability at most `exp (-(w / b ^ 2) h (b t / w))`, where `h u = (1 + u) log (1 + u) - u`. -/
theorem measureReal_integral_add_le_norm_sum_le_bennett {X : ∀ i, β i → E}
    (hX : ∀ i, Measurable (X i)) (h0 : ∀ i, ∀ φ : StrongDual ℝ E, ∫ x, φ (X i x) ∂P i = 0) {b : ℝ}
    (hb : 0 < b) (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ i, ∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 →
      Fintype.card ι * ∫ x, φ (X i x) ^ 2 ∂P i ≤ v) {w : ℝ}
    (hw : v + 2 * b * ∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P = w) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real
        {x | (∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P) + t ≤ ‖∑ i, X i (x i)‖} ≤
      Real.exp (-(w / b ^ 2 * Real.bennettH (b * t / w))) := by
  obtain ⟨D, hDc, hne, hD, hlub⟩ := NormedSpace.exists_countable_isLUB_apply_eq_norm E
  have := hDc.to_subtype
  have := hne.to_subtype
  obtain ⟨hm, hbd, hbd'⟩ := measurable_and_ae_apply_le hX hle hD
  have h := measureReal_integral_add_le_iSup_sum_le_bennett (P := P)
    (f := fun (φ : D) i x ↦ φ.val (X i x)) hm (fun φ i ↦ (h0 i _).ge) hb hbd
    (fun φ i ↦ .of_bound (hm φ i).aestronglyMeasurable b (hbd' φ i)) hv0
    (fun φ i ↦ hv i _ (hD _ φ.property)) (w := w) (t := t)
  simp only [← map_sum, (hlub _).iSup_eq] at h
  exact h hw ht

/-- **Bousquet's inequality for the norm of a sum of independent vectors**, which need not have the
same law. For `n` centered vectors `X i` let `‖X i‖ ≤ b`, and let `v` be a bound for the numbers
`n 𝔼 (φ (X i)) ^ 2`, for all `i` and all functionals `φ` of norm at most `1`. Then
`‖∑ i, X i (x i)‖` minus its mean `m` is sub-gamma on the right with the variance factor
`v + 2 b m` and the scale parameter `b / 3`. -/
theorem hasSubgammaMGF_norm_sum_sub_integral {X : ∀ i, β i → E} (hX : ∀ i, Measurable (X i))
    (h0 : ∀ i, ∀ φ : StrongDual ℝ E, ∫ x, φ (X i x) ∂P i = 0) {b : ℝ≥0} (hb : 0 < b)
    (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) {v : ℝ≥0}
    (hv : ∀ i, ∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 →
      Fintype.card ι * ∫ x, φ (X i x) ^ 2 ∂P i ≤ v) :
    HasSubgammaMGF (fun x ↦ ‖∑ i, X i (x i)‖ - ∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P)
      (v + 2 * b * (∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P).toNNReal) (b / 3) (Measure.pi P) := by
  obtain ⟨D, hDc, hne, hD, hlub⟩ := NormedSpace.exists_countable_isLUB_apply_eq_norm E
  have := hDc.to_subtype
  have := hne.to_subtype
  obtain ⟨hm, hbd, hbd'⟩ := measurable_and_ae_apply_le hX hle hD
  have h := hasSubgammaMGF_iSup_sum_sub_integral (P := P)
    (f := fun (φ : D) i x ↦ φ.val (X i x)) hm (fun φ i ↦ (h0 i _).ge) hb
    hbd
    (fun φ i ↦ .of_bound (hm φ i).aestronglyMeasurable b (hbd' φ i))
    (v := v) fun φ i ↦ hv i _ (hD _ φ.property)
  simpa only [← map_sum, (hlub _).iSup_eq] using h

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- A countable family of functionals gives the norm of the sum as a supremum, and the family has
the properties which are needed for the inequalities of Klein and Rio. -/
private theorem exists_countable_functionals {X : ∀ i, β i → E} (hX : ∀ i, Measurable (X i))
    (h0 : ∀ i, ∀ φ : StrongDual ℝ E, ∫ x, φ (X i x) ∂P i = 0) {b : ℝ}
    (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) {V : ℝ}
    (hV : ∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 → ∑ i, ∫ x, φ (X i x) ^ 2 ∂P i ≤ V) :
    ∃ D : Set (StrongDual ℝ E), Countable D ∧ Nonempty D ∧
      (∀ (φ : D) i, Measurable fun x ↦ φ.val (X i x)) ∧
        (∀ (φ : D) i, ∀ᵐ x ∂P i, |φ.val (X i x)| ≤ b) ∧
          (∀ (φ : D) i, ∫ x, φ.val (X i x) ∂P i = 0) ∧
            (∀ φ : D, ∑ i, ∫ x, φ.val (X i x) ^ 2 ∂P i ≤ V) ∧
              ∀ x : ∀ i, β i, ⨆ φ : D, ∑ i, φ.val (X i (x i)) = ‖∑ i, X i (x i)‖ := by
  obtain ⟨D, hDc, hne, hD, hlub⟩ := NormedSpace.exists_countable_isLUB_apply_eq_norm E
  have := hne.to_subtype
  obtain ⟨hm, -, hbd⟩ := measurable_and_ae_apply_le hX hle hD
  exact ⟨D, hDc.to_subtype, this, hm, hbd, fun φ i ↦ h0 i _, fun φ ↦ hV _ (hD _ φ.property),
    fun x ↦ by simp only [← map_sum, (hlub _).iSup_eq]⟩

/-- **The variance of the norm of a sum of independent vectors, with the variance of the sum.** For
centered vectors `X i`, which need not have the same law, let `‖X i‖ ≤ b`, and let `V` be a bound
for the variance `∑ i, 𝔼 (φ (X i)) ^ 2` of `φ (∑ i, X i)`, for all functionals `φ` of norm at most
`1`. Then the variance of `Z = ‖∑ i, X i‖` is at most `V + 2 b 𝔼 Z`. -/
theorem variance_norm_sum_pi_le_add_two_mul {X : ∀ i, β i → E} (hX : ∀ i, Measurable (X i))
    (h0 : ∀ i, ∀ φ : StrongDual ℝ E, ∫ x, φ (X i x) ∂P i = 0) {b : ℝ} (hb : 0 ≤ b)
    (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) {V : ℝ}
    (hV : ∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 → ∑ i, ∫ x, φ (X i x) ^ 2 ∂P i ≤ V) :
    Var[fun x ↦ ‖∑ i, X i (x i)‖; Measure.pi P] ≤
      V + 2 * b * ∫ x, ‖∑ i, X i (x i)‖ ∂Measure.pi P := by
  obtain ⟨D, _, _, hm, hbd, hmean, hvar, hsup⟩ := exists_countable_functionals hX h0 hle hV
  simpa only [hsup] using variance_iSup_sum_le_add_two_mul_integral hb hm hbd hmean hvar

/-- **The upper tail of the norm of a sum of independent vectors, with the variance of the sum.** In
the situation of `variance_norm_sum_pi_le_add_two_mul` let `v = V + 2 b 𝔼 Z`. Then the probability
of `Z ≥ 𝔼 Z + u` is at most `exp (-u / (4 b) log (1 + 2 log (1 + b u / v)))`. -/
theorem measureReal_integral_add_le_norm_sum_le {X : ∀ i, β i → E} (hX : ∀ i, Measurable (X i))
    (h0 : ∀ i, ∀ φ : StrongDual ℝ E, ∫ x, φ (X i x) ∂P i = 0) {b : ℝ} (hb : 0 < b)
    (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) {V : ℝ}
    (hV : ∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 → ∑ i, ∫ x, φ (X i x) ^ 2 ∂P i ≤ V) {v : ℝ}
    (hv : V + 2 * b * ∫ x, ‖∑ i, X i (x i)‖ ∂Measure.pi P = v) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi P).real
        {x | (∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P) + u ≤ ‖∑ i, X i (x i)‖} ≤
      Real.exp (-(u / (4 * b) * Real.log (1 + 2 * Real.log (1 + b * u / v)))) := by
  obtain ⟨D, _, _, hm, hbd, hmean, hvar, hsup⟩ := exists_countable_functionals hX h0 hle hV
  have h := measureReal_integral_add_le_iSup_sum_le hb hm hbd hmean hvar (v := v) (u := u)
  simp only [hsup] at h
  exact h hv hu

/-- **The lower tail of the norm of a sum of independent vectors.** In the situation of
`variance_norm_sum_pi_le_add_two_mul` let `v = V + 2 b 𝔼 Z`. Then the probability of `Z ≤ 𝔼 Z - u`
is at most `exp (-v / (9 b²) h (3 b u / v))`, where `h u = (1 + u) log (1 + u) - u`. -/
theorem measureReal_norm_sum_le_integral_sub_le {X : ∀ i, β i → E} (hX : ∀ i, Measurable (X i))
    (h0 : ∀ i, ∀ φ : StrongDual ℝ E, ∫ x, φ (X i x) ∂P i = 0) {b : ℝ} (hb : 0 < b)
    (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) {V : ℝ}
    (hV : ∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 → ∑ i, ∫ x, φ (X i x) ^ 2 ∂P i ≤ V) {v : ℝ}
    (hv : V + 2 * b * ∫ x, ‖∑ i, X i (x i)‖ ∂Measure.pi P = v) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi P).real
        {x | ‖∑ i, X i (x i)‖ ≤ (∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P) - u} ≤
      Real.exp (-(v / (9 * b ^ 2) * Real.bennettH (3 * b * u / v))) := by
  obtain ⟨D, _, _, hm, hbd, hmean, hvar, hsup⟩ := exists_countable_functionals hX h0 hle hV
  have h := measureReal_iSup_sum_le_integral_sub_le hb hm hbd hmean hvar (v := v) (u := u)
  simp only [hsup] at h
  exact h hv hu

end ProbabilityTheory
