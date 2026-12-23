/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionSecondVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathFirstVariation

/-!
# The second variation of the recursion of a step path

Let `q₀` be a step path with two equal consecutive values `q₀ (j + 1) = q₀ (j + 2)`. Consider the
paths `q` near `q₀`, and replace the two values `q (j + 1) ≤ q (j + 2)` by their mean. The value of
the recursion changes by `(w / 4) (q (j + 2) - q (j + 1)) ^ 2 (M + o(1))`. Here `M` is the second
moment `𝔼 (U (j + 1)'' (Z (j + 1))) ^ 2` at the path `q₀`, and `w = w₁ w₂ / (w₁ + w₂)` for the
lengths `w₁` and `w₂` of the two intervals of the partition.

## Main declarations

* `SpinGlasses.stepPathSecondDerivSecondMoment`: the second moment `𝔼 (U p'' (Z p)) ^ 2` at a path.
* `SpinGlasses.stepPathDerivSecondMoment_succ_sub_isLittleO`: the asymptotic formula for the
  difference of two consecutive second moments of the first derivative.
* `SpinGlasses.mergeValues`: the path with two consecutive values replaced by their mean.
* `SpinGlasses.eventually_abs_stepPathRecursion_sub_mergeValues_le`: the second variation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {T D D₂ : ℝ} {k j p : ℕ} {ζ q q₀ : ℕ → ℝ}

/-- **The second moment of the second derivative at a step path:** the number `𝔼 (U p'' (Z p)) ^ 2`
for the recursion of the path with the function `f` and the total variance `T`. -/
noncomputable def stepPathSecondDerivSecondMoment (f : ℝ → ℝ) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ)
    (p : ℕ) : ℝ :=
  parisiSecondDerivSecondMoment f (k + 1) ζ
    (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) p 0

theorem stepPathSecondDerivSecondMoment_def (f : ℝ → ℝ) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) (p : ℕ) :
    stepPathSecondDerivSecondMoment f T k ζ q p = parisiSecondDerivSecondMoment f (k + 1) ζ
      (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) p 0 := rfl

/-- **The difference of the second moments at two nearly equal consecutive values of a path:** if
`q₀ p = q₀ (p + 1)`, then `Φ (p + 1) - Φ p = (q (p + 1) - q p) (M + o(1))` for the paths `q` with
`q p ≤ q (p + 1)` that tend to `q₀` at every index. -/
theorem stepPathDerivSecondMoment_succ_sub_isLittleO (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf'' : Continuous (deriv (deriv f))) (T : ℝ)
    (hp : p < k) (ζ : ℕ → ℝ) (h0 : q₀ (p + 1) = q₀ p) :
    (fun q : ℕ → ℝ => stepPathDerivSecondMoment f T k ζ q (p + 1) -
        stepPathDerivSecondMoment f T k ζ q p -
          (q (p + 1) - q p) * stepPathSecondDerivSecondMoment f T k ζ q₀ p)
      =o[𝓝[{q | q p ≤ q (p + 1)}] q₀] fun q => q (p + 1) - q p := by
  have hc : Continuous fun (q : ℕ → ℝ) (i : ℕ) => √(Function.update q (k + 1) T (i + 1) - q i) :=
    continuous_pi fun i => Real.continuous_sqrt.comp
      (((continuous_apply (i + 1)).comp (continuous_id.update (k + 1) continuous_const)).sub
        (continuous_apply i))
  have hne : p + 1 ≠ k + 1 := by omega
  have h := (parisiDerivSecondMoment_succ_sub_isLittleO hf hD hf' hD₂ hf'' (r := k + 1) (p := p)
    (by omega) ζ (δ₀ := fun i => √(Function.update q₀ (k + 1) T (i + 1) - q₀ i))
    (by simp [Function.update_of_ne hne, h0]) 0).comp_tendsto
      ((hc.tendsto q₀).mono_left (nhdsWithin_le_nhds (s := {q | q p ≤ q (p + 1)})))
  have hsq : ∀ᶠ q in 𝓝[{q : ℕ → ℝ | q p ≤ q (p + 1)}] q₀,
      √(Function.update q (k + 1) T (p + 1) - q p) ^ 2 = q (p + 1) - q p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [Function.update_of_ne hne, Real.sq_sqrt (sub_nonneg.2 hq)]
  exact h.congr' (hsq.mono fun q hq => by
    simp only [Function.comp_apply, hq, stepPathDerivSecondMoment_def,
      stepPathSecondDerivSecondMoment_def]) hsq

/-! ### Two consecutive values and their mean -/

/-- **The path with the values at `j + 1` and `j + 2` replaced by their mean,** with the lengths
`ζ (j + 1) - ζ j` and `ζ (j + 2) - ζ (j + 1)` of the two intervals as the weights. -/
noncomputable def mergeValues (ζ : ℕ → ℝ) (j : ℕ) (q : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p = j + 1 ∨ p = j + 2 then
    ((ζ (j + 1) - ζ j) * q (j + 1) + (ζ (j + 2) - ζ (j + 1)) * q (j + 2)) / (ζ (j + 2) - ζ j)
  else q p

theorem mergeValues_def (ζ : ℕ → ℝ) (j : ℕ) (q : ℕ → ℝ) (p : ℕ) : mergeValues ζ j q p =
    if p = j + 1 ∨ p = j + 2 then
      ((ζ (j + 1) - ζ j) * q (j + 1) + (ζ (j + 2) - ζ (j + 1)) * q (j + 2)) / (ζ (j + 2) - ζ j)
    else q p := rfl

/-- The paths with the mean value depend continuously on the path. -/
theorem continuous_mergeValues (ζ : ℕ → ℝ) (j : ℕ) : Continuous (mergeValues ζ j) :=
  continuous_pi fun p => by
    simp only [mergeValues_def]
    split_ifs <;> fun_prop

/-- Two equal values are equal to their mean. -/
theorem mergeValues_of_eq (h : ζ j < ζ (j + 2)) (h0 : q (j + 2) = q (j + 1)) :
    mergeValues ζ j q = q := funext fun p => by
  have := (sub_pos.2 h).ne'
  rw [mergeValues_def]
  split_ifs with hp
  · rw [div_eq_iff this]
    rcases hp with rfl | rfl <;> rw [h0] <;> ring
  · rfl

/-- The differences between the two values and their mean. -/
private theorem mul_sub_mergeValues (h1 : ζ j < ζ (j + 1)) (h2 : ζ (j + 1) < ζ (j + 2))
    (q : ℕ → ℝ) :
    (ζ (j + 1) - ζ j) * (q (j + 1) - mergeValues ζ j q (j + 1)) =
        -((ζ (j + 1) - ζ j) * (ζ (j + 2) - ζ (j + 1)) / (ζ (j + 2) - ζ j) *
          (q (j + 2) - q (j + 1))) ∧
      (ζ (j + 2) - ζ (j + 1)) * (q (j + 2) - mergeValues ζ j q (j + 2)) =
        (ζ (j + 1) - ζ j) * (ζ (j + 2) - ζ (j + 1)) / (ζ (j + 2) - ζ j) *
          (q (j + 2) - q (j + 1)) := by
  have := (sub_pos.2 (h1.trans h2)).ne'
  constructor <;> simp only [mergeValues_def, true_or, or_true, ite_true] <;> field_simp <;> ring

/-- The mean is between the two values. -/
theorem mergeValues_mem_Icc (h1 : ζ j < ζ (j + 1)) (h2 : ζ (j + 1) < ζ (j + 2))
    (hq : q (j + 1) ≤ q (j + 2)) (hp : p = j + 1 ∨ p = j + 2) :
    mergeValues ζ j q p ∈ Icc (q (j + 1)) (q (j + 2)) := by
  have h := sub_pos.2 (h1.trans h2)
  have h3 := mul_le_mul_of_nonneg_left hq (sub_pos.2 h1).le
  have h4 := mul_le_mul_of_nonneg_left hq (sub_pos.2 h2).le
  rw [mergeValues_def, ite_eq_left hp, mem_Icc, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith

/-- The path with the mean value is a step path. -/
theorem IsStepPath.mergeValues (h : IsStepPath k ζ q) (hj : j + 2 ≤ k) :
    IsStepPath k ζ (mergeValues ζ j q) := by
  have h1 : ζ j < ζ (j + 1) := h.strictMonoOn_weight (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega))
    (by omega)
  have h2 : ζ (j + 1) < ζ (j + 2) := h.strictMonoOn_weight (mem_Iic.2 (by omega)) hj (by omega)
  have hq := h.value_le_succ (p := j + 1) (by omega)
  have hle1 := (mergeValues_mem_Icc h1 h2 hq (.inl rfl)).1
  have hle2 := (mergeValues_mem_Icc h1 h2 hq (.inr rfl)).2
  have e : SpinGlasses.mergeValues ζ j q (j + 2) = SpinGlasses.mergeValues ζ j q (j + 1) := by
    simp [mergeValues_def]
  have e0 : ∀ p, ¬(p = j + 1 ∨ p = j + 2) → SpinGlasses.mergeValues ζ j q p = q p := fun p hp => by
    rw [mergeValues_def, ite_eq_right hp]
  refine ⟨h.weight_zero, h.weight_last, h.strictMonoOn_weight, ?_, ?_⟩
  · rw [e0 0 (by omega), h.value_zero]
  · refine monotoneOn_of_le_add_one ordConnected_Iic fun p _ hp hp' => ?_
    have hp'' : p + 1 ≤ k := hp'
    have hs := h.value_le_succ hp''
    rcases lt_trichotomy p (j + 1) with h5 | rfl | h5
    · rcases (Nat.lt_succ_iff.1 h5).eq_or_lt with rfl | h6
      · rw [e0 p (by omega)]; exact hs.trans hle1
      · rwa [e0 p (by omega), e0 (p + 1) (by omega)]
    · exact e.ge
    · rcases (Nat.succ_le_of_lt h5).eq_or_lt with rfl | h6
      · rw [e0 (j + 1 + 1 + 1) (by omega)]; exact hle2.trans hs
      · rwa [e0 p (by omega), e0 (p + 1) (by omega)]

/-- The last value of the path with the mean value is at most the last value of the path. -/
theorem IsStepPath.mergeValues_last_le (h : IsStepPath k ζ q) (hj : j + 2 ≤ k) :
    SpinGlasses.mergeValues ζ j q k ≤ q k := by
  rcases hj.eq_or_lt with rfl | hk
  · exact (mergeValues_mem_Icc (h.strictMonoOn_weight (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega))
      (by omega)) (h.strictMonoOn_weight (mem_Iic.2 (by omega)) self_mem_Iic (by omega))
        (h.value_le_succ (by omega)) (.inr rfl)).2
  · rw [mergeValues_def, ite_eq_right (by omega)]

/-- The first variation in the direction from the mean to the two values. -/
private theorem sum_mul_sub_mergeValues (hj : j + 2 ≤ k) (h1 : ζ j < ζ (j + 1))
    (h2 : ζ (j + 1) < ζ (j + 2)) (q Φ : ℕ → ℝ) :
    ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (q (p + 1) - mergeValues ζ j q (p + 1)) * Φ (p + 1) =
      (ζ (j + 1) - ζ j) * (ζ (j + 2) - ζ (j + 1)) / (ζ (j + 2) - ζ j) * (q (j + 2) - q (j + 1)) *
        (Φ (j + 2) - Φ (j + 1)) := by
  obtain ⟨e1, e2⟩ := mul_sub_mergeValues h1 h2 q
  rw [Finset.sum_eq_add_of_mem j (j + 1) (Finset.mem_range.2 (by omega))
    (Finset.mem_range.2 (by omega)) (by omega) fun p _ hp => ?_, e1,
    show j + 1 + 1 = j + 2 from rfl, e2]
  · ring
  · rw [mergeValues_def, ite_eq_right (by omega), sub_self, mul_zero, zero_mul]

/-- A property of the paths near `q₀` holds on the segments between `g q` and `q`, for a continuous
map `g` that fixes `q₀`. -/
private theorem eventually_forall_segment {g : (ℕ → ℝ) → ℕ → ℝ} (hg : Continuous g)
    (h0 : g q₀ = q₀) {E : (ℕ → ℝ) → Prop} (hE : ∀ᶠ q in 𝓝 q₀, E q) :
    ∀ᶠ q in 𝓝 q₀, ∀ a ∈ Icc (0 : ℝ) 1, E fun p => g q p + a * (q p - g q p) := by
  have hm : ∀ p, Continuous fun z : (ℕ → ℝ) × ℝ => g z.1 p := fun p =>
    (continuous_apply p).comp (hg.comp continuous_fst)
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun a _ => ?_
  have hc : Continuous fun z : (ℕ → ℝ) × ℝ => fun p => g z.1 p + z.2 * (z.1 p - g z.1 p) :=
    continuous_pi fun p => (hm p).add (continuous_snd.mul
      (((continuous_apply p).comp continuous_fst).sub (hm p)))
  have ht := hc.tendsto (q₀, a)
  simp only [h0, sub_self, mul_zero, add_zero] at ht
  exact ht.eventually hE

/-- The derivative of the remainder term along a segment. -/
private theorem norm_first_variation_add_le {w d ε a Δ M : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hε : 0 ≤ ε) (ha : a ∈ Icc (0 : ℝ) 1) (h : |Δ - a * d * M| ≤ ε * (a * d)) :
    ‖-(w * d * Δ) / 2 + w * d ^ 2 * M / 4 * (2 * a)‖ ≤ ε * (w * d ^ 2) := by
  have hwd : 0 ≤ w * d / 2 := by positivity
  calc _ = |-(w * d / 2 * (Δ - a * d * M))| := congrArg abs (by ring)
    _ = w * d / 2 * |Δ - a * d * M| := by rw [abs_neg, abs_mul, abs_of_nonneg hwd]
    _ ≤ w * d / 2 * (ε * (1 * d)) := by gcongr; exact h.trans (by gcongr; exact ha.2)
    _ = ε * (w * d ^ 2) / 2 := by ring
    _ ≤ _ := half_le_self (by positivity)

/-- **The second variation at two equal consecutive values.** Let `q₀ (j + 1) = q₀ (j + 2)`, let `M`
be the second moment `𝔼 (U (j + 1)'' (Z (j + 1))) ^ 2` at `q₀`, and let `w = w₁ w₂ / (w₁ + w₂)` for
the lengths `w₁`, `w₂` of the two intervals. For all step paths `q` near `q₀`, the value of the
recursion at `q` is the value at the path with the mean of `q (j + 1)` and `q (j + 2)`, minus
`(w / 4) (q (j + 2) - q (j + 1)) ^ 2 M`, up to `ε w (q (j + 2) - q (j + 1)) ^ 2`. -/
theorem eventually_abs_stepPathRecursion_sub_mergeValues_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf'' : Continuous (deriv (deriv f))) (T : ℝ)
    (hj : j + 2 ≤ k) (hζ : StrictMonoOn ζ (Iic k)) (h0 : q₀ (j + 2) = q₀ (j + 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 q₀, IsStepPath k ζ q → q k ≤ T →
      |stepPathRecursion f T k ζ q - stepPathRecursion f T k ζ (mergeValues ζ j q) +
        (ζ (j + 1) - ζ j) * (ζ (j + 2) - ζ (j + 1)) / (ζ (j + 2) - ζ j) *
          (q (j + 2) - q (j + 1)) ^ 2 * stepPathSecondDerivSecondMoment f T k ζ q₀ (j + 1) / 4| ≤
      ε * ((ζ (j + 1) - ζ j) * (ζ (j + 2) - ζ (j + 1)) / (ζ (j + 2) - ζ j) *
        (q (j + 2) - q (j + 1)) ^ 2) := by
  have h1 : ζ j < ζ (j + 1) := hζ (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)
  have h2 : ζ (j + 1) < ζ (j + 2) := hζ (mem_Iic.2 (by omega)) hj (by omega)
  have hw := div_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (sub_pos.2 (h1.trans h2))
  set w := (ζ (j + 1) - ζ j) * (ζ (j + 2) - ζ (j + 1)) / (ζ (j + 2) - ζ j)
  set M := stepPathSecondDerivSecondMoment f T k ζ q₀ (j + 1)
  -- the estimate of the second moments holds along the whole segment
  have hseg := eventually_forall_segment (continuous_mergeValues ζ j)
    (mergeValues_of_eq (h1.trans h2) h0)
    (eventually_nhdsWithin_iff.1 ((stepPathDerivSecondMoment_succ_sub_isLittleO hf hD hf' hD₂ hf'' T
      (k := k) (p := j + 1) (by omega) ζ h0).def hε))
  filter_upwards [hseg] with q hq hs hT
  have hs' := hs.mergeValues hj
  have hT' := (hs.mergeValues_last_le hj).trans hT
  have hd := hs.value_le_succ (p := j + 1) (by omega)
  have hder := fun a (ha : a ∈ Icc (0 : ℝ) 1) =>
    (hasDerivWithinAt_stepPathRecursion_segment hf hD hf' hD₂ hs' hs hT' hT ha).add
      (((hasDerivWithinAt_id a _).pow 2).const_mul (w * (q (j + 2) - q (j + 1)) ^ 2 * M / 4))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := ε * (w * (q (j + 2) - q (j + 1)) ^ 2)) hder fun a ha => ?_
  · have e : (fun p => mergeValues ζ j q p + 1 * (q p - mergeValues ζ j q p)) = q :=
      funext fun p => by ring
    have e' : (fun p => mergeValues ζ j q p + 0 * (q p - mergeValues ζ j q p)) =
      mergeValues ζ j q := funext fun p => by ring
    simp only [Pi.add_apply, Pi.pow_apply, id_eq, e, e', Real.norm_eq_abs] at h
    refine (congrArg abs ?_).trans_le h
    ring
  · have ha' := Ico_subset_Icc_self ha
    have hq' := hq a ha'
    have e : mergeValues ζ j q (j + 2) = mergeValues ζ j q (j + 1) := by simp [mergeValues_def]
    have e' : mergeValues ζ j q (j + 1) + a * (q (j + 2) - mergeValues ζ j q (j + 1)) -
        (mergeValues ζ j q (j + 1) + a * (q (j + 1) - mergeValues ζ j q (j + 1))) =
          a * (q (j + 2) - q (j + 1)) := by ring
    have hd' := mul_nonneg ha.1 (sub_nonneg.2 hd)
    simp only [show j + 1 + 1 = j + 2 from rfl, e, e', Real.norm_eq_abs] at hq' hd'
    rw [abs_of_nonneg hd'] at hq'
    have hq'' := hq' (sub_nonneg.1 (hd'.trans_eq e'.symm))
    rw [sum_mul_sub_mergeValues hj h1 h2 q]
    simp only [id_eq, Nat.add_one_sub_one, pow_one, mul_one]
    exact norm_first_variation_add_le hw.le (sub_nonneg.2 hd) hε.le ha' hq''

/-! ### A small first value -/

/-- The path with the first value replaced by `0` is a step path. -/
theorem IsStepPath.update_one_zero (h : IsStepPath k ζ q) :
    IsStepPath k ζ (Function.update q 1 0) where
  weight_zero := h.weight_zero
  weight_last := h.weight_last
  strictMonoOn_weight := h.strictMonoOn_weight
  value_zero := by rw [Function.update_of_ne zero_ne_one, h.value_zero]
  monotoneOn_value := monotoneOn_of_le_add_one ordConnected_Iic fun p _ _ hp => by
    have hp' : p + 1 ≤ k := hp
    rcases p.eq_zero_or_pos with rfl | h0
    · simp [h.value_zero]
    · rw [Function.update_of_ne (show p + 1 ≠ 1 by omega)]
      rcases eq_or_ne p 1 with rfl | h1
      · rw [Function.update_self]; exact h.value_nonneg hp'
      · rw [Function.update_of_ne h1]; exact h.value_le_succ hp'

/-- The first variation in the direction of the first value. -/
private theorem sum_mul_sub_update_one (hk : 1 ≤ k) (ζ q Φ : ℕ → ℝ) :
    ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (q (p + 1) - Function.update q 1 0 (p + 1)) *
      Φ (p + 1) = (ζ 1 - ζ 0) * q 1 * Φ 1 := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hk) fun p _ hp => ?_]
  · simp
  · rw [Function.update_of_ne (by omega), sub_self, mul_zero, zero_mul]

/-- **The effect of a small first value.** Let `q₀ 1 = 0`, let `M` be the second moment
`𝔼 (U 0'' (Z 0)) ^ 2` at `q₀`, which is `(U 0'' 0) ^ 2`, and let `w = ζ 1 - ζ 0`. For all step paths
`q` near `q₀`, the value of the recursion at `q` is at most the value at the path with `0` in place
of `q 1`, minus `w (q 1) ^ 2 (M / 4 - ε)`. -/
theorem eventually_stepPathRecursion_le_sub_update (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf'' : Continuous (deriv (deriv f))) (T : ℝ)
    (hk : 1 ≤ k) (h0 : q₀ 1 = 0) (h0' : q₀ 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 q₀, IsStepPath k ζ q → q k ≤ T →
      stepPathRecursion f T k ζ q ≤ stepPathRecursion f T k ζ (Function.update q 1 0) -
        (ζ 1 - ζ 0) * q 1 ^ 2 * (stepPathSecondDerivSecondMoment f T k ζ q₀ 0 / 4 - ε) := by
  have hu : Function.update q₀ 1 0 = q₀ := by rw [← h0, Function.update_eq_self]
  have hc : Continuous fun q : ℕ → ℝ => Function.update q 1 (0 : ℝ) :=
    continuous_id.update 1 continuous_const
  have hseg := eventually_forall_segment hc hu
    (eventually_nhdsWithin_iff.1 ((stepPathDerivSecondMoment_succ_sub_isLittleO hf hD hf' hD₂ hf'' T
      (k := k) (p := 0) (by omega) ζ (h0.trans h0'.symm)).def hε))
  filter_upwards [hseg] with q hq hs hT
  have hw := sub_pos.2 (hs.strictMonoOn_weight (mem_Iic.2 k.zero_le) (mem_Iic.2 hk) zero_lt_one)
  have hq1 := hs.value_nonneg hk
  have hs' := hs.update_one_zero
  have hT' : Function.update q 1 0 k ≤ T := by
    rcases eq_or_ne k 1 with rfl | hk'
    · rw [Function.update_self]; exact hq1.trans hT
    · rwa [Function.update_of_ne hk']
  set M := stepPathSecondDerivSecondMoment f T k ζ q₀ 0
  have hder := fun a (ha : a ∈ Icc (0 : ℝ) 1) =>
    (hasDerivWithinAt_stepPathRecursion_segment hf hD hf' hD₂ hs' hs hT' hT ha).add
      (((hasDerivWithinAt_id a _).pow 2).const_mul ((ζ 1 - ζ 0) * q 1 ^ 2 * (M - ε) / 4))
  have h := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun a ha => (hder a ha).continuousWithinAt)
    (fun a ha => (hder a (interior_subset ha)).mono interior_subset) (fun a ha => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  · have e : (fun p => Function.update q 1 0 p + 1 * (q p - Function.update q 1 0 p)) = q :=
      funext fun p => by ring
    have e' : (fun p => Function.update q 1 0 p + 0 * (q p - Function.update q 1 0 p)) =
      Function.update q 1 0 := funext fun p => by ring
    simp only [Pi.add_apply, Pi.pow_apply, id_eq, e, e'] at h
    linarith [mul_nonneg (mul_nonneg hw.le (sq_nonneg (q 1))) hε.le]
  · have ha := interior_subset ha
    have haq := mul_nonneg ha.1 hq1
    have hq' := hq a ha
    simp only [zero_add, Function.update_self, Function.update_of_ne zero_ne_one, hs.value_zero,
      sub_zero, sub_self, mul_zero, Real.norm_eq_abs, abs_of_nonneg haq] at hq'
    have h1 := (abs_le.1 (hq' haq)).1
    have h2 : 0 ≤ stepPathDerivSecondMoment f T k ζ
        (fun p => Function.update q 1 0 p + a * (q p - Function.update q 1 0 p)) 0 :=
      parisiDerivSecondMoment_nonneg _ _ _ _ _ _
    rw [sum_mul_sub_update_one hk]
    have h3 := mul_le_mul_of_nonneg_left
      (show a * q 1 * (M - ε) ≤ stepPathDerivSecondMoment f T k ζ
        (fun p => Function.update q 1 0 p + a * (q p - Function.update q 1 0 p)) 1 by linarith)
      (mul_nonneg hw.le hq1)
    simp only [id_eq, Nat.add_one_sub_one, pow_one, mul_one, Nat.cast_ofNat]
    linarith

/-! ### The second moment at a constant path -/

/-- A level with the variance `0` before a level with the weight `1`. -/
private theorem parisiRecursion_two_of_eq_zero (f : ℝ → ℝ) {ζ δ : ℕ → ℝ} (h0 : δ 0 = 0)
    (h1 : ζ 1 = 1) : parisiRecursion f 2 ζ δ =
      fun x => Real.log (∫ y, Real.exp (f (x + δ 1 * y)) ∂gaussianReal 0 1) := by
  rw [parisiRecursion_succ_of_eq_zero f 1 ζ h0]
  funext x
  simp [parisiRecursion_succ, parisiRecursion_zero, h1, logMeanExp_one]

/-- **The second moment of the second derivative at a constant path** with the value `c`: it is
`𝔼 (F''(√c z)) ^ 2` for the function `F x = log 𝔼 exp f(x + √(T - c) ξ)`. -/
theorem stepPathSecondDerivSecondMoment_of_two_intervals (f : ℝ → ℝ) (T : ℝ) (h : IsStepPath 2 ζ q)
    (h0 : q 2 = q 1) : stepPathSecondDerivSecondMoment f T 2 ζ q 1 =
      ∫ z, deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √(T - q 1) * y))
        ∂gaussianReal 0 1)) (√(q 1) * z) ^ 2 ∂gaussianReal 0 1 := by
  rw [stepPathSecondDerivSecondMoment_def, parisiSecondDerivSecondMoment_def,
    parisiRecursion_two_of_eq_zero f (by simp [h0]) h.weight_last]
  simp [parisiRecursionMean_succ, parisiRecursionMean_zero, h.weight_zero, h.value_zero, h0]

/-- The second moment of the second derivative at level `0` for the zero path with one interval. -/
theorem stepPathSecondDerivSecondMoment_of_one_interval (f : ℝ → ℝ) (T : ℝ) (h : IsStepPath 1 ζ q)
    (h0 : q 1 = 0) : stepPathSecondDerivSecondMoment f T 1 ζ q 0 =
      deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √T * y)) ∂gaussianReal 0 1)) 0 ^ 2 := by
  rw [stepPathSecondDerivSecondMoment_def, parisiSecondDerivSecondMoment_def,
    parisiRecursion_two_of_eq_zero f (ζ := fun q => ζ (0 + q)) (by simp [h0, h.value_zero])
      (by simpa using h.weight_last)]
  simp [parisiRecursionMean_zero, h0]

end SpinGlasses
