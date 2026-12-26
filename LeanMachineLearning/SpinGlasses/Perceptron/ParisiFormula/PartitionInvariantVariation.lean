/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.OrderedVariationConcavity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathConjugate

/-!
# Concave functionals of step paths for all partitions

A step path is given by a partition of `[0, 1]` and by its values. Let `L` be a functional of step
paths that depends only on the path as a function, and suppose that for every partition its first
variation has ordered coefficients `ρ` (`IsOrderedStepPathVariation`), which also depend only on the
path as a function. The coefficients of a path `h` are the values of another step path `ρ_h`. This
file proves for paths with any partitions:

* the supporting inequality `L h' ≤ L h - ½ ∫₀¹ (h' - h) ρ_h`;
* concavity of `L`;
* the supremum in the conjugate `S q = sup_h (L h + ½ ∫₀¹ h q)` (`stepPathConjugate`) is attained at
  `h` if `q = ρ_h`.

For the field functional of the Ising perceptron, `S` is the Ising entropy.

## Main declarations

* `SpinGlasses.IsStepPathVariation`: the assumptions on `L` and `ρ`.
* `SpinGlasses.stepPathVariation`: the path `ρ_h`.
* `SpinGlasses.IsStepPathVariation.le_sub_integral`: the supporting inequality.
* `SpinGlasses.IsStepPathVariation.concave`: concavity.
* `SpinGlasses.IsStepPathVariation.stepPathConjugate_eq`: the value of the conjugate at `ρ_h`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 3.1 and Theorem 3.5 (for the
  field functional).
-/

@[expose] public section

open MeasureTheory Set

namespace SpinGlasses

variable {L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ} {ρ : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ} {k k' : ℕ}
  {ζ ζ' h h' : ℕ → ℝ} {u : ℝ}

/-- The step path `ρ_h` with the values of the coefficients `ρ` of the path `h`: on
`[ζ i, ζ (i + 1))` it has the value `ρ k ζ h (i + 1)`. -/
noncomputable def stepPathVariation (ρ : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ) (k : ℕ) (ζ h : ℕ → ℝ) :
    ℝ → ℝ :=
  stepPath k ζ fun p => if p = 0 then 0 else ρ k ζ h p

theorem stepPathVariation_def (ρ : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ) (k : ℕ) (ζ h : ℕ → ℝ) :
    stepPathVariation ρ k ζ h = stepPath k ζ fun p => if p = 0 then 0 else ρ k ζ h p := rfl

/-- Nonnegative numbers that are nondecreasing in the level are the values of a step path with the
partition of a given step path. -/
theorem IsStepPath.of_le_succ (hh : IsStepPath k ζ h) {ρ : ℕ → ℝ} (h0 : ∀ p, 0 ≤ ρ p)
    (hle : ∀ p < k, ρ p ≤ ρ (p + 1)) : IsStepPath k ζ fun p => if p = 0 then 0 else ρ p where
  weight_zero := hh.weight_zero
  weight_last := hh.weight_last
  strictMonoOn_weight := hh.strictMonoOn_weight
  value_zero := ite_eq_left rfl
  monotoneOn_value := by
    intro p _ r hr hpr
    dsimp only
    split_ifs
    · exact le_rfl
    · exact h0 _
    · omega
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hpr
      clear hpr
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        have hr' : p + (n + 1) ≤ k := hr
        exact (ih (mem_Iic.2 (by omega)) (by omega)).trans (hle (p + n) (by omega))

/-- **A functional of step paths with an ordered first variation, for all partitions.** The
functional `L` and the coefficients `ρ` of its first variation depend only on the step path as a
function. The coefficients are nonnegative and nondecreasing in the level. -/
structure IsStepPathVariation (L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (ρ : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ) : Prop where
  /-- For a fixed partition the first variation has ordered coefficients. -/
  isOrdered : ∀ k ζ, IsOrderedStepPathVariation k ζ (L k ζ) (ρ k ζ)
  /-- The functional does not depend on the partition. -/
  eq_of_ae_eq : ∀ {k k' : ℕ} {ζ ζ' h h' : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k' ζ' h' →
    stepPath k ζ h =ᵐ[volume.restrict (Ioo 0 1)] stepPath k' ζ' h' → L k ζ h = L k' ζ' h'
  /-- The coefficients do not depend on the partition. -/
  coeff_eq_of_ae_eq : ∀ {k k' : ℕ} {ζ ζ' h h' : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k' ζ' h' →
    stepPath k ζ h =ᵐ[volume.restrict (Ioo 0 1)] stepPath k' ζ' h' → ∀ {i j : ℕ} {u : ℝ}, i < k →
    j < k' → u ∈ Ico (ζ i) (ζ (i + 1)) → u ∈ Ico (ζ' j) (ζ' (j + 1)) →
    ρ k ζ h (i + 1) = ρ k' ζ' h' (j + 1)
  /-- The coefficients are nonnegative. -/
  coeff_nonneg : ∀ {k : ℕ} {ζ h : ℕ → ℝ}, IsStepPath k ζ h → ∀ p, 0 ≤ ρ k ζ h p
  /-- The coefficients are nondecreasing in the level. -/
  coeff_le_succ : ∀ {k : ℕ} {ζ h : ℕ → ℝ}, IsStepPath k ζ h → ∀ p < k,
    ρ k ζ h p ≤ ρ k ζ h (p + 1)

namespace IsStepPathVariation

/-- The path `ρ_h` is a step path with the partition of `h`. -/
theorem isStepPath (H : IsStepPathVariation L ρ) (hh : IsStepPath k ζ h) :
    IsStepPath k ζ fun p => if p = 0 then 0 else ρ k ζ h p :=
  hh.of_le_succ (H.coeff_nonneg hh) (H.coeff_le_succ hh)

/-- On `[ζ i, ζ (i + 1))` the path `ρ_h` is the coefficient of level `i + 1`. -/
theorem stepPathVariation_of_mem_Ico (H : IsStepPathVariation L ρ) (hh : IsStepPath k ζ h) {i : ℕ}
    (hi : i < k) (hu : u ∈ Ico (ζ i) (ζ (i + 1))) :
    stepPathVariation ρ k ζ h u = ρ k ζ h (i + 1) := by
  rw [stepPathVariation_def, (H.isStepPath hh).stepPath_of_mem_Ico hi hu,
    ite_eq_right i.succ_ne_zero]

/-- **The path `ρ_h` depends only on `h` as a function.** -/
theorem stepPathVariation_eq_of_ae_eq (H : IsStepPathVariation L ρ) (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h')
    (hae : stepPath k ζ h =ᵐ[volume.restrict (Ioo 0 1)] stepPath k' ζ' h')
    (hu : u ∈ Ico (0 : ℝ) 1) :
    stepPathVariation ρ k ζ h u = stepPathVariation ρ k' ζ' h' u := by
  obtain ⟨i, hi, hui⟩ := hh.exists_mem_Ico hu
  obtain ⟨j, hj, huj⟩ := hh'.exists_mem_Ico hu
  rw [H.stepPathVariation_of_mem_Ico hh hi hui, H.stepPathVariation_of_mem_Ico hh' hj huj]
  exact H.coeff_eq_of_ae_eq hh hh' hae hi hj hui huj

/-- **The supporting inequality** for two step paths with any partitions:
`L h' ≤ L h - ½ ∫₀¹ (h' - h) ρ_h`. -/
theorem le_sub_integral (H : IsStepPathVariation L ρ) (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h') :
    L k' ζ' h' ≤ L k ζ h - (∫ u in (0 : ℝ)..1,
      (stepPath k' ζ' h' u - stepPath k ζ h u) * stepPathVariation ρ k ζ h u) / 2 := by
  obtain ⟨K, ξ, b, b', hb, hb', -, -, he, he'⟩ := exists_common_refinement hh hh'
  have hae := ae_eq_of_eqOn_Ico he
  have e := (H.isOrdered K ξ).le_sub_sum hb hb'
  rw [H.eq_of_ae_eq hb hh hae, H.eq_of_ae_eq hb' hh' (ae_eq_of_eqOn_Ico he')] at e
  have h1 := integral_congr_of_eqOn_Ico
    (g := fun u => (stepPath K ξ b' u - stepPath K ξ b u) * stepPathVariation ρ K ξ b u)
    (g' := fun u => (stepPath k' ζ' h' u - stepPath k ζ h u) * stepPathVariation ρ k ζ h u)
    (fun u hu => by rw [he u hu, he' u hu, H.stepPathVariation_eq_of_ae_eq hb hh hae hu])
    (left_mem_Icc.2 zero_le_one)
  have h2 := hb.integral_eq_sum
    (g := fun u => (stepPath K ξ b' u - stepPath K ξ b u) * stepPathVariation ρ K ξ b u)
    (c := fun i => (b' (i + 1) - b (i + 1)) * ρ K ξ b (i + 1))
    (fun i hi u hu => by rw [hb.stepPath_of_mem_Ico hi hu, hb'.stepPath_of_mem_Ico hi hu,
      H.stepPathVariation_of_mem_Ico hb hi hu]) K.zero_le
  rw [hb.weight_zero, ← Finset.range_eq_Ico] at h2
  rw [← h1, h2]
  simpa only [mul_assoc] using e

/-- The product of a step path with the path `ρ_h` is integrable. -/
theorem intervalIntegrable_mul (H : IsStepPathVariation L ρ) (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h') :
    IntervalIntegrable (fun u => stepPath k' ζ' h' u * stepPathVariation ρ k ζ h u) volume 0 1 :=
  hh'.intervalIntegrable_mul (H.isStepPath hh).monotone_stepPath.intervalIntegrable

/-- **The functional is concave** for step paths with any partitions: if the step path `g` is equal
to `(1 - a) h + a h'` as a function, with `0 ≤ a ≤ 1`, then `(1 - a) L h + a L h' ≤ L g`. -/
theorem concave (H : IsStepPathVariation L ρ) {K : ℕ} {ξ g : ℕ → ℝ} (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h') (hg : IsStepPath K ξ g) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hgh : ∀ u ∈ Ico (0 : ℝ) 1,
      stepPath K ξ g u = (1 - a) * stepPath k ζ h u + a * stepPath k' ζ' h' u) :
    (1 - a) * L k ζ h + a * L k' ζ' h' ≤ L K ξ g := by
  have h1 := mul_le_mul_of_nonneg_left (H.le_sub_integral hg hh) (sub_nonneg.2 ha.2)
  have h2 := mul_le_mul_of_nonneg_left (H.le_sub_integral hg hh') ha.1
  have h3 := integral_congr_of_eqOn_Ico
    (g := fun u => stepPath K ξ g u * stepPathVariation ρ K ξ g u)
    (g' := fun u => (1 - a) * (stepPath k ζ h u * stepPathVariation ρ K ξ g u) +
      a * (stepPath k' ζ' h' u * stepPathVariation ρ K ξ g u))
    (fun u hu => by rw [hgh u hu]; ring) (left_mem_Icc.2 zero_le_one)
  have hi := H.intervalIntegrable_mul hg hh
  have hi' := H.intervalIntegrable_mul hg hh'
  have hig := H.intervalIntegrable_mul hg hg
  rw [intervalIntegral.integral_add (hi.const_mul _) (hi'.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h3
  simp only [sub_mul] at h1 h2
  rw [intervalIntegral.integral_sub hi hig] at h1
  rw [intervalIntegral.integral_sub hi' hig] at h2
  linear_combination h1 + h2 + h3 / 2

/-- **The conjugate at the path `ρ_h`** is `L h + ½ ∫₀¹ h ρ_h`: by the supporting inequality, `h` is
a maximizer. In particular the value is finite. -/
theorem stepPathConjugate_eq (H : IsStepPathVariation L ρ) (hh : IsStepPath k ζ h) :
    stepPathConjugate L (stepPathVariation ρ k ζ h) = ((L k ζ h +
      (∫ u in (0 : ℝ)..1, stepPath k ζ h u * stepPathVariation ρ k ζ h u) / 2 : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun k' ζ' => iSup₂_le fun h' hh' => EReal.coe_le_coe_iff.2 ?_)
    (le_stepPathConjugate L _ hh)
  have h1 := H.le_sub_integral hh hh'
  simp only [sub_mul] at h1
  rw [intervalIntegral.integral_sub (H.intervalIntegrable_mul hh hh')
    (H.intervalIntegrable_mul hh hh)] at h1
  linarith

end IsStepPathVariation

end SpinGlasses
