/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.OrderedVariationConcavity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement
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
* `SpinGlasses.IsStepPathVariation.concave_add_integral_sq`: concavity with a quadratic term, if the
  coefficients grow at least linearly when all the values increase by the same number.
* `SpinGlasses.IsStepPathVariation.stepPathConjugate_eq`: the value of the conjugate at `ρ_h`.
* `SpinGlasses.IsStepPathVariation.add_integral_le_min`: cutting off a path at a level `K`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 3.1 and Theorem 3.5 (for the
  field functional).
-/

@[expose] public section

open MeasureTheory Set

namespace SpinGlasses

variable {L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ} {ρ : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ} {k k' : ℕ}
  {ζ ζ' h h' : ℕ → ℝ} {u K c : ℝ} {q : ℝ → ℝ}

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
  isOrdered : ∀ k ζ K, IsOrderedStepPathVariation k ζ K (L k ζ) (ρ k ζ)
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

/-- **The supporting inequality with a quadratic term** for two step paths with any partitions and
with values at most `T`. If the coefficients of the paths with values at most `2 T` grow at least by
`κ a` when all the values increase by `a`, then
`L h' ≤ L h - ½ ∫₀¹ (h' - h) ρ_h - κ/4 ∫₀¹ (h' - h)²`. -/
theorem le_sub_integral_sub_integral_sq (H : IsStepPathVariation L ρ) {κ T : ℝ}
    (hκ : ∀ {k : ℕ} {ζ h h' : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k ζ h' → h' k ≤ 2 * T →
      ∀ {a : ℝ}, 0 ≤ a → (∀ i < k, h' (i + 1) = h (i + 1) + a) → ∀ p < k,
        ρ k ζ h (p + 1) + κ * a ≤ ρ k ζ h' (p + 1))
    (hh : IsStepPath k ζ h) (hh' : IsStepPath k' ζ' h') (hT : h k ≤ T) (hT' : h' k' ≤ T) :
    L k' ζ' h' ≤ L k ζ h - (∫ u in (0 : ℝ)..1,
      (stepPath k' ζ' h' u - stepPath k ζ h u) * stepPathVariation ρ k ζ h u) / 2 -
        κ / 4 * ∫ u in (0 : ℝ)..1, (stepPath k' ζ' h' u - stepPath k ζ h u) ^ 2 := by
  obtain ⟨K, ξ, b, b', hb, hb', hbT, hbT', he, he'⟩ := exists_common_refinement hh hh'
  have hae := ae_eq_of_eqOn_Ico he
  have e := (H.isOrdered K ξ (2 * T)).le_sub_sum_sub_sum_sq hκ hb hb'
    (by gcongr; exact hbT.trans hT) (by gcongr; exact hbT'.trans hT')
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
  have h3 := integral_congr_of_eqOn_Ico
    (g := fun u => (stepPath K ξ b' u - stepPath K ξ b u) ^ 2)
    (g' := fun u => (stepPath k' ζ' h' u - stepPath k ζ h u) ^ 2)
    (fun u hu => by rw [he u hu, he' u hu]) (left_mem_Icc.2 zero_le_one)
  have h4 := hb.integral_eq_sum (g := fun u => (stepPath K ξ b' u - stepPath K ξ b u) ^ 2)
    (c := fun i => (b' (i + 1) - b (i + 1)) ^ 2) (fun i hi u hu => by
      rw [hb.stepPath_of_mem_Ico hi hu, hb'.stepPath_of_mem_Ico hi hu]) K.zero_le
  rw [hb.weight_zero, ← Finset.range_eq_Ico] at h2 h4
  rw [← h1, h2, ← h3, h4]
  simpa only [mul_assoc] using e

/-- **The supporting inequality** for two step paths with any partitions:
`L h' ≤ L h - ½ ∫₀¹ (h' - h) ρ_h`. -/
theorem le_sub_integral (H : IsStepPathVariation L ρ) (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h') :
    L k' ζ' h' ≤ L k ζ h - (∫ u in (0 : ℝ)..1,
      (stepPath k' ζ' h' u - stepPath k ζ h u) * stepPathVariation ρ k ζ h u) / 2 := by
  simpa using H.le_sub_integral_sub_integral_sq (κ := 0) (T := max (h k) (h' k'))
    (fun {k ζ _ _} hg hg' hK {_} ha heq p hp => by
      simpa using (H.isOrdered k ζ _).le_of_add_const hg hg' hK ha heq p hp)
    hh hh' (le_max_left _ _) (le_max_right _ _)

/-- The product of a step path with the path `ρ_h` is integrable. -/
theorem intervalIntegrable_mul (H : IsStepPathVariation L ρ) (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h') :
    IntervalIntegrable (fun u => stepPath k' ζ' h' u * stepPathVariation ρ k ζ h u) volume 0 1 :=
  hh'.intervalIntegrable_mul (H.isStepPath hh).monotone_stepPath.intervalIntegrable

/-- **Strong concavity** for step paths with any partitions and with values at most `T`. Let the
step path `g` be equal to `(1 - a) h + a h'` as a function, with `0 ≤ a ≤ 1`. If the coefficients of
the paths with values at most `2 T` grow at least by `κ b` when all the values increase by `b`, then
`(1 - a) L h + a L h' + κ/4 a (1 - a) ∫₀¹ (h' - h)² ≤ L g`. -/
theorem concave_add_integral_sq (H : IsStepPathVariation L ρ) {κ T : ℝ}
    (hκ : ∀ {k : ℕ} {ζ h h' : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k ζ h' → h' k ≤ 2 * T →
      ∀ {b : ℝ}, 0 ≤ b → (∀ i < k, h' (i + 1) = h (i + 1) + b) → ∀ p < k,
        ρ k ζ h (p + 1) + κ * b ≤ ρ k ζ h' (p + 1))
    {K : ℕ} {ξ g : ℕ → ℝ} (hh : IsStepPath k ζ h) (hh' : IsStepPath k' ζ' h') (hT : h k ≤ T)
    (hT' : h' k' ≤ T) (hg : IsStepPath K ξ g) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hgh : ∀ u ∈ Ico (0 : ℝ) 1,
      stepPath K ξ g u = (1 - a) * stepPath k ζ h u + a * stepPath k' ζ' h' u) :
    (1 - a) * L k ζ h + a * L k' ζ' h' + κ / 4 * (a * (1 - a)) *
      ∫ u in (0 : ℝ)..1, (stepPath k' ζ' h' u - stepPath k ζ h u) ^ 2 ≤ L K ξ g := by
  have ha' := sub_nonneg.2 ha.2
  have hgT : g K ≤ T := hg.value_le_of_forall_stepPath_le fun u hu => by
    rw [hgh u ⟨hu.1.le, hu.2⟩]
    linarith [mul_le_mul_of_nonneg_left ((hh.stepPath_le u).trans hT) ha',
      mul_le_mul_of_nonneg_left ((hh'.stepPath_le u).trans hT') ha.1]
  have h1 := mul_le_mul_of_nonneg_left (H.le_sub_integral_sub_integral_sq hκ hg hh hgT hT) ha'
  have h2 := mul_le_mul_of_nonneg_left (H.le_sub_integral_sub_integral_sq hκ hg hh' hgT hT') ha.1
  have h3 := integral_congr_of_eqOn_Ico
    (g := fun u => stepPath K ξ g u * stepPathVariation ρ K ξ g u)
    (g' := fun u => (1 - a) * (stepPath k ζ h u * stepPathVariation ρ K ξ g u) +
      a * (stepPath k' ζ' h' u * stepPathVariation ρ K ξ g u))
    (fun u hu => by rw [hgh u hu]; ring) (left_mem_Icc.2 zero_le_one)
  have h4 := integral_congr_of_eqOn_Ico (g := fun u => (stepPath k ζ h u - stepPath K ξ g u) ^ 2)
    (g' := fun u => a ^ 2 * (stepPath k' ζ' h' u - stepPath k ζ h u) ^ 2)
    (fun u hu => by rw [hgh u hu]; ring) (left_mem_Icc.2 zero_le_one)
  have h5 := integral_congr_of_eqOn_Ico (g := fun u => (stepPath k' ζ' h' u - stepPath K ξ g u) ^ 2)
    (g' := fun u => (1 - a) ^ 2 * (stepPath k' ζ' h' u - stepPath k ζ h u) ^ 2)
    (fun u hu => by rw [hgh u hu]; ring) (left_mem_Icc.2 zero_le_one)
  have hi := H.intervalIntegrable_mul hg hh
  have hi' := H.intervalIntegrable_mul hg hh'
  have hig := H.intervalIntegrable_mul hg hg
  rw [intervalIntegral.integral_add (hi.const_mul _) (hi'.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h3
  rw [intervalIntegral.integral_const_mul] at h4 h5
  simp only [sub_mul] at h1 h2
  rw [intervalIntegral.integral_sub hi hig, h4] at h1
  rw [intervalIntegral.integral_sub hi' hig, h5] at h2
  linear_combination h1 + h2 + h3 / 2

/-- **The functional is concave** for step paths with any partitions: if the step path `g` is equal
to `(1 - a) h + a h'` as a function, with `0 ≤ a ≤ 1`, then `(1 - a) L h + a L h' ≤ L g`. -/
theorem concave (H : IsStepPathVariation L ρ) {K : ℕ} {ξ g : ℕ → ℝ} (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h') (hg : IsStepPath K ξ g) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hgh : ∀ u ∈ Ico (0 : ℝ) 1,
      stepPath K ξ g u = (1 - a) * stepPath k ζ h u + a * stepPath k' ζ' h' u) :
    (1 - a) * L k ζ h + a * L k' ζ' h' ≤ L K ξ g := by
  simpa using H.concave_add_integral_sq (κ := 0) (fun {k ζ _ _} hg hg' hK {_} hb heq p hp => by
    simpa using (H.isOrdered k ζ _).le_of_add_const hg hg' hK hb heq p hp)
    hh hh' (le_max_left _ _) (le_max_right _ _) hg ha hgh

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

/-- **Fields can be cut off at a level `K`.** Suppose that the last coefficient of every path with
the last value `K` is at least `c`, and let `q ≤ c` almost everywhere. If a path `h` is replaced by
`min h K`, then `L h + ½ ∫ h q` does not decrease. So the supremum in the conjugate of `L` at `q`
can be taken over the paths with values in `[0, K]`. -/
theorem IsStepPathVariation.add_integral_le_min (H : IsStepPathVariation L ρ) (hK : 0 ≤ K)
    (hc : ∀ {k : ℕ} {ζ h : ℕ → ℝ}, IsStepPath k ζ h → h k = K → c ≤ ρ k ζ h k)
    (hq : IntervalIntegrable q volume 0 1) (hqc : ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u ≤ c)
    (hh : IsStepPath k ζ h) : IsStepPath k ζ (fun p => min (h p) K) ∧
      L k ζ h + (∫ u in (0 : ℝ)..1, stepPath k ζ h u * q u) / 2 ≤ L k ζ (fun p => min (h p) K) +
        (∫ u in (0 : ℝ)..1, stepPath k ζ (fun p => min (h p) K) u * q u) / 2 := by
  have hg : IsStepPath k ζ fun p => min (h p) K :=
    hh.comp (fun _ _ hab => min_le_min_right K hab) (min_eq_left hK)
  refine ⟨hg, ?_⟩
  have h1 := H.le_sub_integral hg hh
  have hi := (hh.intervalIntegrable_mul hq).sub (hg.intervalIntegrable_mul hq)
  have hi' := (H.intervalIntegrable_mul hg hh).sub (H.intervalIntegrable_mul hg hg)
  simp only [← sub_mul] at hi hi'
  have h2 : ∫ u in (0 : ℝ)..1, (stepPath k ζ h u - stepPath k ζ (fun p => min (h p) K) u) * q u ≤
      ∫ u in (0 : ℝ)..1, (stepPath k ζ h u - stepPath k ζ (fun p => min (h p) K) u) *
        stepPathVariation ρ k ζ (fun p => min (h p) K) u := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hi hi' ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hqc, ae_restrict_mem measurableSet_Ioo] with u hu hu01
    obtain ⟨i, hik, hui⟩ := hh.exists_mem_Ico ⟨hu01.1.le, hu01.2⟩
    rw [H.stepPathVariation_of_mem_Ico hg hik hui, hh.stepPath_of_mem_Ico hik hui,
      hg.stepPath_of_mem_Ico hik hui]
    rcases le_total (h (i + 1)) K with hle | hle
    · simp [min_eq_left hle]
    · have hk : K ≤ h k := hle.trans (hh.value_le_last hik)
      obtain ⟨ξ, hξ, hξi, hξe⟩ := hg.exists_last_level hik (by
        rw [min_eq_right hle, min_eq_right hk])
      refine mul_le_mul_of_nonneg_left (hu.trans ?_) (sub_nonneg.2 (min_le_left _ _))
      rw [H.coeff_eq_of_ae_eq hg hξ (ae_eq_of_eqOn_Ico fun _ _ => (congrFun hξe _).symm) hik
        i.lt_succ_self (left_mem_Ico.2 (hg.strictMonoOn_weight hik.le hik i.lt_succ_self))
        (by rw [← hξi]; exact left_mem_Ico.2 (hξ.strictMonoOn_weight (mem_Iic.2 i.le_succ)
          self_mem_Iic i.lt_succ_self))]
      exact hc hξ (min_eq_right hle)
  simp only [sub_mul] at h2
  rw [intervalIntegral.integral_sub (hh.intervalIntegrable_mul hq) (hg.intervalIntegrable_mul hq)]
    at h2
  simp only [← sub_mul] at h2
  linarith

end SpinGlasses
