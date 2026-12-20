/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionTerminalVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalConcavity

/-!
# The overlap path of a field path and the supporting inequality for all partitions

A field path `h` of the Ising perceptron gives the path `ρ_h` whose values are the second moments
`𝔼 (U i' (Z i)) ^ 2` of the derivatives of the field recursion. It is a step path with values in
`[0, 1]`. This file proves that `ρ_h` depends only on `h` as a function, and not on the partition.
With it, the supporting inequality for the field functional `ℓ` has the form
`ℓ(h') ≤ ℓ(h) - ½ ∫₀¹ (h' - h) ρ_h` for any two step paths, with different partitions. So `h` is a
maximizer in the definition of the entropy `S(ρ_h)`.

## Main declarations

* `SpinGlasses.stepPathDerivSecondMoment_eq_of_ae_eq`: the second moments do not depend on the
  partition, for any terminal function with a bounded derivative.
* `SpinGlasses.fieldOverlapPath`: the path `ρ_h`.
* `SpinGlasses.isingFieldFunctional_le_sub_integral`: the supporting inequality.
* `SpinGlasses.isingFieldFunctional_concave`: concavity for step paths with any partitions.
* `SpinGlasses.isingEntropy_fieldOverlapPath`: `S(ρ_h) = ℓ(h) + ½ ∫₀¹ h ρ_h`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 3.1 and Theorem 3.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D T u : ℝ} {k k' : ℕ} {ζ ζ' q q' h h' : ℕ → ℝ}

/-! ### Independence of the partition -/

/-- A sum over `m + n` levels with increasing weights, restricted to the weight `v`: the first `m`
levels contribute for `v ≤ u`, and the last `n` levels for `u < v`, if `u` separates the weights. -/
private theorem sum_ite_split {m n : ℕ} {ζ c : ℕ → ℝ} (h1 : ∀ p < m, ζ p ≤ u)
    (h2 : ∀ p < n, u < ζ (m + p)) (v : ℝ) :
    ∑ p ∈ Finset.range m, (if ζ p = v then c p else 0) =
        (if v ≤ u then ∑ p ∈ Finset.range (m + n), (if ζ p = v then c p else 0) else 0) ∧
      ∑ p ∈ Finset.range n, (if ζ (m + p) = v then c (m + p) else 0) =
        if v ≤ u then 0 else ∑ p ∈ Finset.range (m + n), (if ζ p = v then c p else 0) := by
  rw [Finset.sum_range_add]
  split_ifs with hv
  · have : ∑ p ∈ Finset.range n, (if ζ (m + p) = v then c (m + p) else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => ite_eq_right
        (hv.trans_lt (h2 p (Finset.mem_range.1 hp))).ne'
    exact ⟨by rw [this, add_zero], this⟩
  · have : ∑ p ∈ Finset.range m, (if ζ p = v then c p else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => ite_eq_right
        ((h1 p (Finset.mem_range.1 hp)).trans_lt (not_le.1 hv)).ne
    exact ⟨this, by rw [this, zero_add]⟩

/-- **The second moments do not depend on the partition** (the last statement of Lemma 3.1): if two
step paths are equal as functions, and if `u` is in the interval `i` of the first partition and in
the interval `j` of the second one, then the second moments at these two intervals are equal. -/
theorem stepPathDerivSecondMoment_eq_of_ae_eq (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (h : IsStepPath k ζ q) (h' : IsStepPath k' ζ' q') (hT : q k ≤ T)
    (hT' : q' k' ≤ T) (hae : stepPath k ζ q =ᵐ[volume.restrict (Ioo 0 1)] stepPath k' ζ' q')
    {i j : ℕ} (hi : i < k) (hj : j < k') (hu : u ∈ Ico (ζ i) (ζ (i + 1)))
    (hu' : u ∈ Ico (ζ' j) (ζ' (j + 1))) :
    stepPathDerivSecondMoment f T k ζ q (i + 1) =
      stepPathDerivSecondMoment f T k' ζ' q' (j + 1) := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hsep : ∀ {k i : ℕ} {ζ q : ℕ → ℝ}, IsStepPath k ζ q → i < k → u ∈ Ico (ζ i) (ζ (i + 1)) →
      (∀ p < i + 1, ζ p ≤ u) ∧ ∀ p < k + 1 - (i + 1), u < ζ (i + 1 + p) := fun h hi hu =>
    ⟨fun p hp => (h.strictMonoOn_weight.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 hi.le)
      (by omega)).trans hu.1, fun p hp => hu.2.trans_le (h.strictMonoOn_weight.monotoneOn
        (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega))⟩
  have hsum := sum_sq_sqrt_increment_eq_of_ae_eq h h' hT hT' hae
  have s := fun v => sum_ite_split (c := fun p => √(Function.update q (k + 1) T (p + 1) - q p) ^ 2)
    (hsep h hi hu).1 (hsep h hi hu).2 v
  have s' := fun v => sum_ite_split
    (c := fun p => √(Function.update q' (k' + 1) T (p + 1) - q' p) ^ 2)
    (hsep h' hj hu').1 (hsep h' hj hu').2 v
  rw [show i + 1 + (k + 1 - (i + 1)) = k + 1 by omega] at s
  rw [show j + 1 + (k' + 1 - (j + 1)) = k' + 1 by omega] at s'
  have hmono : ∀ {k i : ℕ} {ζ q : ℕ → ℝ}, IsStepPath k ζ q → i < k →
      StrictMonoOn ζ (Iio (i + 1)) ∧
        StrictMonoOn (fun p => ζ (i + 1 + p)) (Iio (k + 1 - (i + 1))) := fun h hi =>
    ⟨h.strictMonoOn_weight.mono fun p hp => mem_Iic.2 (by have := mem_Iio.1 hp; omega),
      fun p hp r hr hpr => h.strictMonoOn_weight (mem_Iic.2 (by have := mem_Iio.1 hp; omega))
        (mem_Iic.2 (by have := mem_Iio.1 hr; omega)) (by omega)⟩
  have hU := parisiRecursion_eq_of_forall_sum_eq hm hO (hmono h hi).2 (hmono h' hj).2
    (δ := fun p => √(Function.update q (k + 1) T (i + 1 + p + 1) - q (i + 1 + p)))
    (δ' := fun p => √(Function.update q' (k' + 1) T (j + 1 + p + 1) - q' (j + 1 + p)))
    fun v => by rw [(s v).2, (s' v).2, hsum]
  obtain ⟨-, h2, -⟩ := deriv_parisiRecursion hf hD (k' + 1 - (j + 1)) (fun p => ζ' (j + 1 + p))
    fun p => √(Function.update q' (k' + 1) T (j + 1 + p + 1) - q' (j + 1 + p))
  rw [stepPathDerivSecondMoment_def, stepPathDerivSecondMoment_def, parisiDerivSecondMoment_def,
    parisiDerivSecondMoment_def, hU]
  refine congrFun (parisiRecursionMean_eq_of_forall_sum_eq (C := D ^ 2)
    (measurable_parisiRecursion hm _ _ _) (isBigO_parisiRecursion hm hO _ _ _)
    ((measurable_deriv _).pow_const 2) (fun x => ?_) (hmono h hi).1 (hmono h' hj).1
    fun v => by rw [(s v).1, (s' v).1, hsum]) 0
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h2 x) 2

/-! ### The overlap path -/

/-- **The overlap path `ρ_h` of a field path `h`** (Eq. (3.6)): on `[ζ i, ζ (i + 1))` it has the
value `𝔼 (U (i + 1)' (Z (i + 1))) ^ 2`, the second moment of the derivative in the field
recursion. -/
noncomputable def fieldOverlapPath (k : ℕ) (ζ h : ℕ → ℝ) : ℝ → ℝ :=
  stepPath k ζ fun p => if p = 0 then 0 else fieldDerivSecondMoment k ζ h p

theorem fieldOverlapPath_def (k : ℕ) (ζ h : ℕ → ℝ) : fieldOverlapPath k ζ h =
    stepPath k ζ fun p => if p = 0 then 0 else fieldDerivSecondMoment k ζ h p := rfl

/-- The overlap path is a step path with the partition of the field path. -/
theorem isStepPath_fieldOverlapPath (hh : IsStepPath k ζ h) :
    IsStepPath k ζ fun p => if p = 0 then 0 else fieldDerivSecondMoment k ζ h p where
  weight_zero := hh.weight_zero
  weight_last := hh.weight_last
  strictMonoOn_weight := hh.strictMonoOn_weight
  value_zero := ite_eq_left rfl
  monotoneOn_value := by
    have h0 := fun p => fieldDerivSecondMoment_mem_Icc k ζ h p
    have key : ∀ p n : ℕ, p + n ≤ k →
        fieldDerivSecondMoment k ζ h p ≤ fieldDerivSecondMoment k ζ h (p + n) := by
      intro p n
      induction n with
      | zero => exact fun _ => le_rfl
      | succ n ih =>
        intro hn
        exact (ih (by omega)).trans (fieldDerivSecondMoment_le_succ ζ h (by omega))
    intro p hp r hr hpr
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hpr
    dsimp only
    split_ifs
    · exact le_rfl
    · exact (h0 _).1
    · omega
    · exact key p n hr

/-- The values of the overlap path are at most `1`. -/
theorem fieldOverlapPath_le_one (hh : IsStepPath k ζ h) (u : ℝ) : fieldOverlapPath k ζ h u ≤ 1 :=
  ((isStepPath_fieldOverlapPath hh).stepPath_le u).trans (by
    split_ifs
    exacts [zero_le_one, (fieldDerivSecondMoment_mem_Icc k ζ h k).2])

/-- On the step `[ζ i, ζ (i + 1))` the overlap path is the second moment of level `i + 1`. -/
theorem fieldOverlapPath_of_mem_Ico (hh : IsStepPath k ζ h) {i : ℕ} (hi : i < k)
    (hu : u ∈ Ico (ζ i) (ζ (i + 1))) :
    fieldOverlapPath k ζ h u = fieldDerivSecondMoment k ζ h (i + 1) := by
  rw [fieldOverlapPath_def, (isStepPath_fieldOverlapPath hh).stepPath_of_mem_Ico hi hu,
    ite_eq_right i.succ_ne_zero]

/-- **The overlap path depends only on the field path as a function.** -/
theorem fieldOverlapPath_eq_of_ae_eq (hh : IsStepPath k ζ h) (hh' : IsStepPath k' ζ' h')
    (hae : stepPath k ζ h =ᵐ[volume.restrict (Ioo 0 1)] stepPath k' ζ' h')
    (hu : u ∈ Ico (0 : ℝ) 1) :
    fieldOverlapPath k ζ h u = fieldOverlapPath k' ζ' h' u := by
  obtain ⟨i, hi, hui⟩ := hh.exists_mem_Ico hu
  obtain ⟨j, hj, huj⟩ := hh'.exists_mem_Ico hu
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds (max (h k) (h' k') / 2)
  rw [fieldOverlapPath_of_mem_Ico hh hi hui, fieldOverlapPath_of_mem_Ico hh' hj huj,
    ← stepPathDerivSecondMoment_log_cosh_sub hh (le_max_left _ (h' k')) hi,
    ← stepPathDerivSecondMoment_log_cosh_sub hh' (le_max_right (h k) _) hj]
  exact stepPathDerivSecondMoment_eq_of_ae_eq h1 h2 hh hh' (le_max_left _ _) (le_max_right _ _) hae
    hi hj hui huj

/-! ### The supporting inequality -/

/-- **The supporting inequality for the field functional** (Theorem 3.5, Eq. (3.12)), for two step
paths with any partitions: `ℓ(h') ≤ ℓ(h) - ½ ∫₀¹ (h' - h) ρ_h`. -/
theorem isingFieldFunctional_le_sub_integral (hh : IsStepPath k ζ h) (hh' : IsStepPath k' ζ' h') :
    isingFieldFunctional k' ζ' h' ≤ isingFieldFunctional k ζ h -
      (∫ u in (0 : ℝ)..1, (stepPath k' ζ' h' u - stepPath k ζ h u) * fieldOverlapPath k ζ h u) /
        2 := by
  obtain ⟨K, ξ, b, b', hb, hb', -, -, he, he'⟩ := exists_common_refinement hh hh'
  have hae := ae_eq_of_eqOn_Ico he
  have e := isingFieldFunctional_le_sub_sum hb hb'
  rw [isingFieldFunctional_eq_of_ae_eq hb hh hae, isingFieldFunctional_eq_of_ae_eq hb' hh'
    (ae_eq_of_eqOn_Ico he')] at e
  have h1 := integral_congr_of_eqOn_Ico
    (g := fun u => (stepPath K ξ b' u - stepPath K ξ b u) * fieldOverlapPath K ξ b u)
    (g' := fun u => (stepPath k' ζ' h' u - stepPath k ζ h u) * fieldOverlapPath k ζ h u)
    (fun u hu => by rw [he u hu, he' u hu, fieldOverlapPath_eq_of_ae_eq hb hh hae hu])
    (left_mem_Icc.2 zero_le_one)
  have h2 := hb.integral_eq_sum
    (g := fun u => (stepPath K ξ b' u - stepPath K ξ b u) * fieldOverlapPath K ξ b u)
    (c := fun i => (b' (i + 1) - b (i + 1)) * fieldDerivSecondMoment K ξ b (i + 1))
    (fun i hi u hu => by rw [hb.stepPath_of_mem_Ico hi hu, hb'.stepPath_of_mem_Ico hi hu,
      fieldOverlapPath_of_mem_Ico hb hi hu]) K.zero_le
  rw [hb.weight_zero, ← Finset.range_eq_Ico] at h2
  rw [← h1, h2]
  simpa only [mul_assoc] using e

/-- The product of a step path with an overlap path is integrable. -/
private theorem intervalIntegrable_stepPath_mul (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h') :
    IntervalIntegrable (fun u => stepPath k' ζ' h' u * fieldOverlapPath k ζ h u) volume 0 1 :=
  hh'.intervalIntegrable_mul
    (isStepPath_fieldOverlapPath hh).monotone_stepPath.intervalIntegrable

/-- **The field functional is concave** (Theorem 3.5), for step paths with any partitions: if the
step path `g` is equal to `(1 - a) h + a h'` as a function, with `0 ≤ a ≤ 1`, then
`(1 - a) ℓ(h) + a ℓ(h') ≤ ℓ(g)`. -/
theorem isingFieldFunctional_concave {K : ℕ} {ξ g : ℕ → ℝ} (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h') (hg : IsStepPath K ξ g) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hgh : ∀ u ∈ Ico (0 : ℝ) 1,
      stepPath K ξ g u = (1 - a) * stepPath k ζ h u + a * stepPath k' ζ' h' u) :
    (1 - a) * isingFieldFunctional k ζ h + a * isingFieldFunctional k' ζ' h' ≤
      isingFieldFunctional K ξ g := by
  have h1 := mul_le_mul_of_nonneg_left (isingFieldFunctional_le_sub_integral hg hh)
    (sub_nonneg.2 ha.2)
  have h2 := mul_le_mul_of_nonneg_left (isingFieldFunctional_le_sub_integral hg hh') ha.1
  have h3 := integral_congr_of_eqOn_Ico
    (g := fun u => stepPath K ξ g u * fieldOverlapPath K ξ g u)
    (g' := fun u => (1 - a) * (stepPath k ζ h u * fieldOverlapPath K ξ g u) +
      a * (stepPath k' ζ' h' u * fieldOverlapPath K ξ g u))
    (fun u hu => by rw [hgh u hu]; ring) (left_mem_Icc.2 zero_le_one)
  have hi := intervalIntegrable_stepPath_mul hg hh
  have hi' := intervalIntegrable_stepPath_mul hg hh'
  have hig := intervalIntegrable_stepPath_mul hg hg
  rw [intervalIntegral.integral_add (hi.const_mul _) (hi'.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h3
  simp only [sub_mul] at h1 h2
  rw [intervalIntegral.integral_sub hi hig] at h1
  rw [intervalIntegral.integral_sub hi' hig] at h2
  linear_combination h1 + h2 + h3 / 2

/-- **The entropy of an overlap path:** `S(ρ_h) = ℓ(h) + ½ ∫₀¹ h ρ_h`. By the supporting inequality,
the path `h` is a maximizer in the supremum that defines `S(ρ_h)`. In particular this entropy is
finite. -/
theorem isingEntropy_fieldOverlapPath (hh : IsStepPath k ζ h) :
    isingEntropy (fieldOverlapPath k ζ h) = ((isingFieldFunctional k ζ h +
      (∫ u in (0 : ℝ)..1, stepPath k ζ h u * fieldOverlapPath k ζ h u) / 2 : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun k' ζ' => iSup₂_le fun h' hh' => EReal.coe_le_coe_iff.2 ?_)
    (le_isingEntropy _ hh)
  have h1 := isingFieldFunctional_le_sub_integral hh hh'
  simp only [sub_mul] at h1
  rw [intervalIntegral.integral_sub (intervalIntegrable_stepPath_mul hh hh')
    (intervalIntegrable_stepPath_mul hh hh)] at h1
  linarith

end SpinGlasses
