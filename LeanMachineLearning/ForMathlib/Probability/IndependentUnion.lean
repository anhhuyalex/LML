/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpProductApproximation
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Unions of independent events and maxima of independent variables

For independent events the union bound is sharp up to a constant: with `S = ∑ i, P (A i)`,
`(1 - e⁻¹) min 1 S ≤ 1 - exp (-S) ≤ P (⋃ i, A i) ≤ min 1 S`.

So the maximum of independent real variables is at least `z` with probability at least
`1 - exp (-∑ i, P (z ≤ X i))`. If `z ≥ 0`, this gives a lower bound for the expected maximum. The
variables may have different laws.

## Main results

* `ProbabilityTheory.iIndep.measureReal_biUnion_eq_one_sub_prod`: the probability of a union.
* `ProbabilityTheory.iIndep.one_sub_exp_neg_sum_le_measureReal_biUnion`: the lower bound for events
  of independent `σ`-algebras; `ProbabilityTheory.iIndepSet.mul_min_one_sum_le_measureReal_biUnion`:
  the form with the minimum, for independent events.
* `ProbabilityTheory.iIndepFun.mul_exp_neg_le_measureReal_exists_mem`: the probability that one
  of the variables lies in its set, for example the tail of the maximum;
  `ProbabilityTheory.iIndepFun.mul_exp_neg_le_measureReal_exists_ge_of_convexOn`: the form for a
  convex rate function.
* `ProbabilityTheory.iIndepFun.mul_one_sub_exp_neg_sum_sub_le_integral_sup'`: the expected maximum.

## References

* R. van Handel, *Probability in High Dimension*, Problem 5.1(a)–(d).
-/

open MeasureTheory Set
open Real (exp log)

public section

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {s : Finset ι}

/-- **The probability of a union of independent events** is `1 - ∏ i, (1 - P (A i))`, for events
`A i` of independent `σ`-algebras. -/
theorem iIndep.measureReal_biUnion_eq_one_sub_prod {m : ι → MeasurableSpace Ω}
    (h : iIndep m P) {A : ι → Set Ω} (hAm : ∀ i ∈ s, MeasurableSet[m i] (A i))
    (hA : ∀ i ∈ s, NullMeasurableSet (A i) P) :
    P.real (⋃ i ∈ s, A i) = 1 - ∏ i ∈ s, (1 - P.real (A i)) := by
  have := h.isProbabilityMeasure
  have hinter : P.real (⋃ i ∈ s, A i)ᶜ = ∏ i ∈ s, (1 - P.real (A i)) := by
    rw [compl_iUnion₂, measureReal_def, h.meas_biInter fun i hi ↦ (hAm i hi).compl,
      ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i hi ↦ probReal_compl_eq_one_sub₀ (hA i hi)
  rw [← hinter, probReal_compl_eq_one_sub₀ (s.nullMeasurableSet_biUnion hA), sub_sub_cancel]

/-- **The union of independent events**: `P (⋃ i, A i) ≥ 1 - exp (-∑ i, P (A i))` for events `A i`
of independent `σ`-algebras. -/
theorem iIndep.one_sub_exp_neg_sum_le_measureReal_biUnion {m : ι → MeasurableSpace Ω}
    (h : iIndep m P) {A : ι → Set Ω} (hAm : ∀ i ∈ s, MeasurableSet[m i] (A i))
    (hA : ∀ i ∈ s, NullMeasurableSet (A i) P) :
    1 - exp (-∑ i ∈ s, P.real (A i)) ≤ P.real (⋃ i ∈ s, A i) := by
  have := h.isProbabilityMeasure
  rw [h.measureReal_biUnion_eq_one_sub_prod hAm hA]
  exact sub_le_sub_left (Real.prod_one_sub_le_exp_neg_sum fun _ _ ↦ measureReal_le_one) 1

/-- `(1 - e⁻¹) min 1 x ≤ 1 - exp (-x)` for `x ≥ 0`, by convexity of the exponential function. -/
theorem _root_.Real.one_sub_exp_neg_one_mul_min_le {x : ℝ} (hx : 0 ≤ x) :
    (1 - exp (-1)) * min 1 x ≤ 1 - exp (-x) := by
  have h0 : 0 ≤ min 1 x := le_min zero_le_one hx
  have h := convexOn_exp.2 (mem_univ 0) (mem_univ (-1)) (sub_nonneg.2 (min_le_left 1 x)) h0
    (sub_add_cancel 1 _)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at h
  linarith [Real.exp_le_exp.2 (neg_le_neg (min_le_right 1 x))]

/-- **The union bound is sharp for independent events**, up to the factor `1 - e⁻¹`. -/
theorem iIndepSet.mul_min_one_sum_le_measureReal_biUnion {A : ι → Set Ω} (h : iIndepSet A P)
    (hA : ∀ i ∈ s, NullMeasurableSet (A i) P) :
    (1 - exp (-1)) * min 1 (∑ i ∈ s, P.real (A i)) ≤ P.real (⋃ i ∈ s, A i) :=
  (Real.one_sub_exp_neg_one_mul_min_le (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)).trans
    (iIndep.one_sub_exp_neg_sum_le_measureReal_biUnion h
      (fun _ _ ↦ MeasurableSpace.measurableSet_generateFrom rfl) hA)

section Mem

variable {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {X : (i : ι) → Ω → β i}
  {B : (i : ι) → Set (β i)}

/-- One of the independent variables `X i` lies in its set `B i` with probability at least
`1 - exp (-∑ i, P (X i ∈ B i))`. The variables may take values in different spaces. -/
theorem iIndepFun.one_sub_exp_neg_sum_le_measureReal_exists_mem (hX : iIndepFun X P)
    (hm : ∀ i ∈ s, AEMeasurable (X i) P) (hB : ∀ i ∈ s, MeasurableSet (B i)) :
    1 - exp (-∑ i ∈ s, P.real {ω | X i ω ∈ B i}) ≤ P.real {ω | ∃ i ∈ s, X i ω ∈ B i} := by
  have h := iIndep.one_sub_exp_neg_sum_le_measureReal_biUnion (s := s) hX.iIndep
    (A := fun i ↦ {ω | X i ω ∈ B i}) (fun i hi ↦ ⟨B i, hB i hi, rfl⟩)
    fun i hi ↦ (hm i hi).nullMeasurableSet_preimage (hB i hi)
  convert h using 2
  ext ω
  simp

/-- **One of many independent rare events**: if `P (X i ∈ B i) ≥ exp (-a)` for all `i ∈ s`, and
`a ≤ log |s| + u` with `u ≥ 0`, then some `X i` lies in `B i` with probability at least
`(1 - e⁻¹) exp (-u)`. For `B i = [z, ∞)` this is the tail of the maximum (van Handel, Problem
5.1(b)). -/
theorem iIndepFun.mul_exp_neg_le_measureReal_exists_mem (hX : iIndepFun X P)
    (hm : ∀ i ∈ s, AEMeasurable (X i) P) (hB : ∀ i ∈ s, MeasurableSet (B i)) (hs : s.Nonempty)
    {a u : ℝ} (hu : 0 ≤ u) (htail : ∀ i ∈ s, exp (-a) ≤ P.real {ω | X i ω ∈ B i})
    (ha : a ≤ log s.card + u) :
    (1 - exp (-1)) * exp (-u) ≤ P.real {ω | ∃ i ∈ s, X i ω ∈ B i} := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hsum : exp (-u) ≤ ∑ i ∈ s, P.real {ω | X i ω ∈ B i} := by
    refine le_trans ?_ (s.card_nsmul_le_sum _ _ htail)
    rw [nsmul_eq_mul]
    nth_rw 1 [← Real.exp_log hcard]
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  refine le_trans ?_ ((Real.one_sub_exp_neg_one_mul_min_le (Real.exp_nonneg (-u))).trans
    ((sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg hsum)) 1).trans
      (hX.one_sub_exp_neg_sum_le_measureReal_exists_mem hm hB)))
  rw [min_eq_right (Real.exp_le_one_iff.2 (neg_nonpos.2 hu))]

end Mem

variable {X : ι → Ω → ℝ}

/-- **A convex rate function** (van Handel, Problem 5.1(c)): suppose that `P (y ≤ X i) ≥ exp (-η y)`
for `y ≥ 0`, where `η` is convex on `[0, ∞)`. If `z, x ≥ 0`, `η z ≤ 2 log |s|` and `η (2 x) ≥ 0`,
then the maximum is at least `z / 2 + x` with probability at least
`(1 - e⁻¹) exp (-η (2 x) / 2)`. -/
theorem iIndepFun.mul_exp_neg_le_measureReal_exists_ge_of_convexOn (hX : iIndepFun X P)
    (hm : ∀ i ∈ s, AEMeasurable (X i) P) (hs : s.Nonempty) {η : ℝ → ℝ}
    (hη : ConvexOn ℝ (Set.Ici 0) η)
    (htail : ∀ i ∈ s, ∀ y, 0 ≤ y → exp (-η y) ≤ P.real {ω | y ≤ X i ω}) {z x : ℝ} (hz : 0 ≤ z)
    (hzs : η z ≤ 2 * log s.card) (hx : 0 ≤ x) (hηx : 0 ≤ η (2 * x)) :
    (1 - exp (-1)) * exp (-(η (2 * x) / 2)) ≤ P.real {ω | ∃ i ∈ s, z / 2 + x ≤ X i ω} := by
  refine hX.mul_exp_neg_le_measureReal_exists_mem (B := fun _ ↦ Ici (z / 2 + x)) hm
    (fun _ _ ↦ measurableSet_Ici) hs (by positivity)
    (fun i hi ↦ htail i hi _ (by positivity)) ?_
  have h := hη.2 (Set.mem_Ici.2 hz) (Set.mem_Ici.2 (by positivity : 0 ≤ 2 * x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * z + 1 / 2 * (2 * x) = z / 2 + x by ring] at h
  linarith

/-- The expected maximum is at least `z P (max ≥ z) - 𝔼 (X i₀)⁻`, for all `z` and `i₀`. -/
theorem mul_measureReal_exists_ge_sub_le_integral_sup' [IsFiniteMeasure P]
    (hint : ∀ i ∈ s, Integrable (X i) P) {i₀ : ι} (hi₀ : i₀ ∈ s) (z : ℝ) :
    z * P.real {ω | ∃ i ∈ s, z ≤ X i ω} - ∫ ω, (X i₀ ω)⁻ ∂P ≤
      ∫ ω, s.sup' ⟨i₀, hi₀⟩ (fun i ↦ X i ω) ∂P := by
  set A : Set Ω := {ω | ∃ i ∈ s, z ≤ X i ω} with hA
  have hAm : NullMeasurableSet A P := by
    have : A = ⋃ i ∈ s, X i ⁻¹' Ici z := by ext ω; simp [hA]
    rw [this]
    exact s.nullMeasurableSet_biUnion fun i hi ↦
      (hint i hi).aemeasurable.nullMeasurableSet_preimage measurableSet_Ici
  have hind : Integrable (A.indicator fun _ ↦ z) P := (integrable_const z).indicator₀ hAm
  have hneg : Integrable (fun ω ↦ (X i₀ ω)⁻) P := (hint i₀ hi₀).neg_part
  calc z * P.real A - ∫ ω, (X i₀ ω)⁻ ∂P = ∫ ω, (A.indicator (fun _ ↦ z) ω - (X i₀ ω)⁻) ∂P := by
        rw [integral_sub hind hneg, integral_indicator₀ hAm]
        simp [mul_comm]
    _ ≤ _ := integral_mono (hind.sub hneg) (integrable_finset_sup' _ hint) fun ω ↦ ?_
  have h2 := negPart_nonneg (X i₀ ω)
  by_cases h : ω ∈ A
  · obtain ⟨i, hi, hzi⟩ := id h
    have h1 := s.le_sup' (fun i ↦ X i ω) hi
    simp only [indicator_of_mem h]
    linarith
  · have h1 := s.le_sup' (fun i ↦ X i ω) hi₀
    have h3 := neg_le_negPart (X i₀ ω)
    simp only [indicator_of_notMem h]
    linarith

/-- **The expected maximum of independent variables** (van Handel, Problem 5.1(d)): for `z ≥ 0` and
any `i₀`, `𝔼 max X ≥ z (1 - exp (-∑ i, P (z ≤ X i))) - 𝔼 (X i₀)⁻`. -/
theorem iIndepFun.mul_one_sub_exp_neg_sum_sub_le_integral_sup' (hX : iIndepFun X P)
    (hint : ∀ i ∈ s, Integrable (X i) P) {i₀ : ι} (hi₀ : i₀ ∈ s) {z : ℝ} (hz : 0 ≤ z) :
    z * (1 - exp (-∑ i ∈ s, P.real {ω | z ≤ X i ω})) - ∫ ω, (X i₀ ω)⁻ ∂P ≤
      ∫ ω, s.sup' ⟨i₀, hi₀⟩ (fun i ↦ X i ω) ∂P := by
  have := hX.isProbabilityMeasure
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (hX.one_sub_exp_neg_sum_le_measureReal_exists_mem (B := fun _ ↦ Ici z)
      (fun i hi ↦ (hint i hi).aemeasurable) fun _ _ ↦ measurableSet_Ici) hz)
      _).trans (mul_measureReal_exists_ge_sub_le_integral_sup' hint hi₀ z)

end ProbabilityTheory
