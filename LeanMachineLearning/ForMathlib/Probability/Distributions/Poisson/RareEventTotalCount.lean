/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.ParameterDerivative

/-!
# The total count on a rare event

For independent Poisson counts `n_C ~ Po(r_C)` and an event `B` of small probability, the total
count `R = ∑ n_C` satisfies `E[R 1_B] ≤ (t P(B) + E R² / t) / 2` for every `t > 0`, with
`E R² = Λ + Λ²`, `Λ = ∑ r_C`: the elementary inequality `R 1_B ≤ (t 1_B + R² / t) / 2`.

## Main declaration

* `ProbabilityTheory.integral_indicator_total_count_le`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

variable {M : Type*} [Fintype M]

/-- Size-biasing one coordinate of a product of Poisson laws adds one to that coordinate. -/
theorem integral_mul_eval_pi_poissonMeasure [DecidableEq M] (r : M → ℝ≥0) (i : M)
    (f : (M → ℕ) → ℝ) :
    ∫ n, (n i : ℝ) * f n ∂Measure.pi (fun j => poissonMeasure (r j)) =
      r i * ∫ n, f (n + Pi.single i 1) ∂Measure.pi (fun j => poissonMeasure (r j)) := by
  rw [integral_pi_poissonMeasure_eq_tsum, integral_pi_poissonMeasure_eq_tsum, ← tsum_mul_left]
  let w (j : M) (n : ℕ) : ℝ := Real.exp (-r j) * (r j : ℝ) ^ n / n.factorial
  simp only [smul_eq_mul]
  change (∑' n : M → ℕ, (∏ j, w j (n j)) * ((n i : ℝ) * f n)) =
    ∑' n : M → ℕ, r i * ((∏ j, w j (n j)) * f (n + Pi.single i 1))
  rw [← tsum_add_single_one_eq (G := fun n : M → ℕ => (∏ j, w j (n j)) * (n i * f n)) i
    (fun n hn => by simp [hn])]
  refine tsum_congr fun n => ?_
  have hs : (∏ j ∈ univ.erase i, w j ((n + (Pi.single i 1 : M → ℕ)) j)) =
      ∏ j ∈ univ.erase i, w j (n j) := by
    refine prod_congr rfl fun j hj => ?_
    simp [Pi.single_eq_of_ne (ne_of_mem_erase hj)]
  rw [← mul_prod_erase _ _ (mem_univ i), hs,
    ← mul_prod_erase _ (fun j => w j (n j)) (mem_univ i)]
  simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
  have hw : w i (n i + 1) * ((n i : ℝ) + 1) = r i * w i (n i) := poissonWeight_succ_mul _ _
  calc _ = (w i (n i + 1) * ((n i : ℝ) + 1)) *
      ((∏ j ∈ univ.erase i, w j (n j)) * f (n + Pi.single i 1)) := by ring
    _ = _ := by rw [hw]; ring

/-- The expected total count on an event is a weighted sum of its probabilities after adding
one occurrence. This retains the dependence between the event and the count. -/
theorem integral_indicator_total_count_eq_sum [DecidableEq M] (r : M → ℝ≥0) (B : Set (M → ℕ)) :
    ∫ n, B.indicator (fun n : M → ℕ => ((∑ i, n i : ℕ) : ℝ)) n
        ∂Measure.pi (fun i => poissonMeasure (r i)) =
      ∑ i, (r i : ℝ) * (Measure.pi fun j => poissonMeasure (r j)).real
        {n | n + Pi.single i 1 ∈ B} := by
  let P : Measure (M → ℕ) := Measure.pi fun j => poissonMeasure (r j)
  have hi (i : M) : Integrable (fun n : M → ℕ => (n i : ℝ)) P :=
    (measurePreserving_eval (fun j => poissonMeasure (r j)) i).integrable_comp_of_integrable
      (integrable_id_poissonMeasure (r i))
  have hsum (n : M → ℕ) : B.indicator (fun n : M → ℕ => ((∑ i, n i : ℕ) : ℝ)) n =
      ∑ i, B.indicator (fun n : M → ℕ => (n i : ℝ)) n := by
    by_cases hn : n ∈ B <;> simp [hn]
  calc _ = (∫ n, ∑ i, B.indicator (fun n : M → ℕ => (n i : ℝ)) n ∂P) :=
      integral_congr_ae (ae_of_all _ hsum)
    _ = ∑ i, ∫ n, B.indicator (fun n : M → ℕ => (n i : ℝ)) n ∂P :=
      integral_finsetSum _ fun i _ => (hi i).indicator (Set.to_countable B).measurableSet
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      have h (n : M → ℕ) : B.indicator (fun n : M → ℕ => (n i : ℝ)) n =
          (n i : ℝ) * B.indicator (fun _ => (1 : ℝ)) n := by
        by_cases hn : n ∈ B <;> simp [hn]
      simp only [h]
      rw [integral_mul_eval_pi_poissonMeasure]
      congr 1
      have he (n : M → ℕ) : B.indicator (fun _ => (1 : ℝ)) (n + Pi.single i 1) =
          {x : M → ℕ | x + Pi.single i 1 ∈ B}.indicator (fun _ => (1 : ℝ)) n := by
        simp [Set.indicator]
      simp only [he]
      rw [integral_indicator_const _ (Set.to_countable _).measurableSet, smul_eq_mul, mul_one]

/-- If an extra occurrence in coordinate `i` can create the event only when a coordinate in
`neighbors i` is occupied, the expected count on the event is controlled by those rates. -/
theorem integral_indicator_total_count_le_of_add_single [DecidableEq M] (r : M → ℝ≥0)
    (B : Set (M → ℕ)) (neighbors : M → Finset M)
    (hadd : ∀ i n, n + Pi.single i 1 ∈ B → n ∈ B ∨ ∃ j ∈ neighbors i, n j ≠ 0) :
    ∫ n, B.indicator (fun n : M → ℕ => ((∑ i, n i : ℕ) : ℝ)) n
        ∂Measure.pi (fun i => poissonMeasure (r i)) ≤
      ∑ i, (r i : ℝ) * ((Measure.pi fun j => poissonMeasure (r j)).real B +
        ∑ j ∈ neighbors i, (r j : ℝ)) := by
  let P : Measure (M → ℕ) := Measure.pi fun j => poissonMeasure (r j)
  have heval (j : M) : P {n | n j ≠ 0} ≤ r j := by
    have hmp := measurePreserving_eval (fun j => poissonMeasure (r j)) j
    change P ((fun n : M → ℕ => n j) ⁻¹' ({0}ᶜ : Set ℕ)) ≤ r j
    rw [← Measure.map_apply hmp.measurable (measurableSet_singleton 0).compl, hmp.map_eq]
    exact poissonMeasure_ne_zero_le (r j)
  rw [integral_indicator_total_count_eq_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (r i).2
  have hs : {n : M → ℕ | n + Pi.single i 1 ∈ B} ⊆
      B ∪ ⋃ j ∈ neighbors i, {n : M → ℕ | n j ≠ 0} := by
    intro n hn
    rcases hadd i n hn with h | ⟨j, hj, h⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hj, h⟩)
  have hbound : P {n | n + Pi.single i 1 ∈ B} ≤ P B + ∑ j ∈ neighbors i, (r j : ℝ≥0∞) :=
    (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add_right
      ((measure_biUnion_finset_le _ _).trans (sum_le_sum fun j _ => heval j)) _))
  have hfinite : ∑ j ∈ neighbors i, (r j : ℝ≥0∞) ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun j _ => ENNReal.coe_ne_top
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top P B, hfinite⟩) hbound
  rw [ENNReal.toReal_add (measure_ne_top P B) hfinite,
    ENNReal.toReal_sum (fun j _ => ENNReal.coe_ne_top)] at ht
  exact ht

/-- **The total Poisson count on a rare event.** For independent counts `n_C ~ Po(r_C)`, an event
`B` with probability at most `K` and any `t > 0`,
`E[(∑ n_C) 1_B] ≤ (t K + (Λ + Λ²) / t) / 2`, `Λ = ∑ r_C`. -/
theorem integral_indicator_total_count_le (r : M → ℝ≥0) (B : Set (M → ℕ)) {K t : ℝ} (ht : 0 < t)
    (hB : (Measure.pi fun C : M => poissonMeasure (r C)).real B ≤ K) :
    ∫ n, B.indicator (fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ)) n
        ∂Measure.pi (fun C : M => poissonMeasure (r C)) ≤
      (t * K + ((∑ C, r C : ℝ≥0) + (∑ C, r C : ℝ≥0) ^ 2) / t) / 2 := by
  set P : Measure (M → ℕ) := Measure.pi fun C : M => poissonMeasure (r C) with hP
  have hlaw := hasLaw_sum_pi_poissonMeasure r
  have hBm : MeasurableSet B := (Set.to_countable B).measurableSet
  have hsq : Integrable (fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ) ^ 2) P := by
    exact hlaw.integrable_comp (f := fun m : ℕ => (m : ℝ) ^ 2)
      (integrable_pow_natCast_poissonMeasure (∑ C, r C) 2)
  have hsqv : ∫ n, ((∑ C, n C : ℕ) : ℝ) ^ 2 ∂P = (∑ C, r C : ℝ≥0) + (∑ C, r C : ℝ≥0) ^ 2 := by
    have := hlaw.integral_comp (f := fun m : ℕ => (m : ℝ) ^ 2)
      (measurable_from_nat (f := fun m : ℕ => (m : ℝ) ^ 2)).aestronglyMeasurable
    rw [Function.comp_def] at this
    rw [this, integral_sq_poissonMeasure]
  have hind : Integrable (B.indicator fun _ : M → ℕ => t) P :=
    (integrable_const t).indicator hBm
  have hpt : ∀ n, B.indicator (fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ)) n ≤
      (B.indicator (fun _ => t) n + ((∑ C, n C : ℕ) : ℝ) ^ 2 / t) / 2 := by
    intro n
    by_cases hn : n ∈ B
    · simp only [Set.indicator_of_mem hn]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← sub_nonneg]
      have : (t + ((∑ C, n C : ℕ) : ℝ) ^ 2 / t) - ((∑ C, n C : ℕ) : ℝ) * 2 =
          (t - ((∑ C, n C : ℕ) : ℝ)) ^ 2 / t := by field_simp; ring
      rw [this]; positivity
    · simp only [Set.indicator_of_notMem hn]
      positivity
  have hint : Integrable (fun n : M → ℕ => (B.indicator (fun _ => t) n +
      ((∑ C, n C : ℕ) : ℝ) ^ 2 / t) / 2) P := ((hind.add (hsq.div_const t)).div_const 2)
  have hmeas : AEStronglyMeasurable (B.indicator fun n : M → ℕ =>
      ((∑ C, n C : ℕ) : ℝ)) P :=
    (measurable_of_countable _).aestronglyMeasurable
  calc _ ≤ ∫ n, (B.indicator (fun _ => t) n + ((∑ C, n C : ℕ) : ℝ) ^ 2 / t) / 2 ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun n => Set.indicator_nonneg
          (fun _ _ => Nat.cast_nonneg _) n) hint (ae_of_all _ hpt)
    _ = (t * P.real B + (∫ n, ((∑ C, n C : ℕ) : ℝ) ^ 2 ∂P) / t) / 2 := by
        rw [integral_div, integral_add hind (hsq.div_const t), integral_indicator_const t hBm,
          integral_div, smul_eq_mul]
        ring
    _ ≤ _ := by
        rw [hsqv]
        have := mul_le_mul_of_nonneg_left hB ht.le
        linarith

/-- The comparison error is controlled by the expected count on the event where the
two functions differ. -/
theorem abs_integral_sub_integral_poissonMeasure_le_mul_indicator (r : M → ℝ≥0) (B : Set (M → ℕ))
    (f : (M → ℕ) → ℝ) (h : ℕ → ℝ) {c₁ c₂ : ℝ}
    (hf : ∀ n, |f n| ≤ c₁ * ((∑ C, n C : ℕ) : ℝ)) (hh : ∀ m : ℕ, |h m| ≤ c₂ * m)
    (hgood : ∀ n ∉ B, f n = h (∑ C, n C)) :
    |∫ n, f n ∂Measure.pi (fun C : M => poissonMeasure (r C)) -
        ∫ m, h m ∂poissonMeasure (∑ C, r C)| ≤
      (c₁ + c₂) * ∫ n, B.indicator (fun n : M → ℕ => ((∑ i, n i : ℕ) : ℝ)) n
        ∂Measure.pi (fun i => poissonMeasure (r i)) := by
  set P : Measure (M → ℕ) := Measure.pi fun C : M => poissonMeasure (r C) with hP
  have hRlaw := hasLaw_sum_pi_poissonMeasure r
  have hRint : Integrable (fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ)) P := by
    have := integrable_id_poissonMeasure (∑ C, r C)
    rw [← hRlaw.map_eq] at this
    exact (integrable_map_measure
      (measurable_from_nat (f := fun m : ℕ => (m : ℝ))).aestronglyMeasurable
      hRlaw.aemeasurable).1 this
  have hfm : Measurable f := measurable_of_countable f
  have hhm : Measurable fun n : M → ℕ => h (∑ C, n C) :=
    (measurable_from_nat (f := h)).comp (measurable_of_countable _)
  have hfi : Integrable f P := (hRint.const_mul c₁).mono' hfm.aestronglyMeasurable
    (ae_of_all _ fun n => by simpa using hf n)
  have hhi : Integrable (fun n : M → ℕ => h (∑ C, n C)) P :=
    (hRint.const_mul c₂).mono' hhm.aestronglyMeasurable
      (ae_of_all _ fun n => by rw [Real.norm_eq_abs]; exact hh _)
  have hmap : ∫ m, h m ∂poissonMeasure (∑ C, r C) = ∫ n, h (∑ C, n C) ∂P := by
    rw [← hRlaw.map_eq, integral_map hRlaw.aemeasurable
      (measurable_from_nat (f := h)).aestronglyMeasurable]
  rw [hmap, ← integral_sub hfi hhi]
  have hpt : ∀ n, |f n - h (∑ C, n C)| ≤
      (c₁ + c₂) * B.indicator (fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ)) n := by
    intro n
    by_cases hn : n ∈ B
    · rw [Set.indicator_of_mem hn]
      calc _ ≤ |f n| + |h (∑ C, n C)| := abs_sub _ _
        _ ≤ _ := by linarith [hf n, hh (∑ C, n C)]
    · rw [Set.indicator_of_notMem hn, hgood n hn]; simp
  have hBm : MeasurableSet B := (Set.to_countable B).measurableSet
  have hind : Integrable (B.indicator fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ)) P :=
    hRint.indicator hBm
  calc _ ≤ ∫ n, |f n - h (∑ C, n C)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ n, (c₁ + c₂) * B.indicator (fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ)) n ∂P :=
        integral_mono (hfi.sub hhi).abs (hind.const_mul _) hpt
    _ = _ := integral_const_mul _ _

/-- **Replacing a function of the counts by a function of the total count off a rare event.**
Let `n_C ~ Po(r_C)` be independent, `R = ∑ n_C`, and let `f` (of the counts) and `h` (of the total
count) satisfy `|f n| ≤ c₁ R(n)`, `|h m| ≤ c₂ m`. If `f n = h (R n)` off an event `B` of probability
at most `K`, then for every `t > 0`
`|E f(n) - E_{m ~ Po(Λ)} h(m)| ≤ (c₁ + c₂) (t K + (Λ + Λ²) / t) / 2`, `Λ = ∑ r_C`. -/
theorem abs_integral_sub_integral_poissonMeasure_le (r : M → ℝ≥0) (B : Set (M → ℕ))
    (f : (M → ℕ) → ℝ) (h : ℕ → ℝ) {c₁ c₂ K t : ℝ} (ht : 0 < t) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hf : ∀ n, |f n| ≤ c₁ * ((∑ C, n C : ℕ) : ℝ)) (hh : ∀ m : ℕ, |h m| ≤ c₂ * m)
    (hgood : ∀ n ∉ B, f n = h (∑ C, n C))
    (hB : (Measure.pi fun C : M => poissonMeasure (r C)).real B ≤ K) :
    |∫ n, f n ∂Measure.pi (fun C : M => poissonMeasure (r C)) -
        ∫ m, h m ∂poissonMeasure (∑ C, r C)| ≤
      (c₁ + c₂) * ((t * K + ((∑ C, r C : ℝ≥0) + (∑ C, r C : ℝ≥0) ^ 2) / t) / 2) :=
  (abs_integral_sub_integral_poissonMeasure_le_mul_indicator r B f h hf hh hgood).trans
    (mul_le_mul_of_nonneg_left (integral_indicator_total_count_le r B ht hB) (add_nonneg hc₁ hc₂))

end ProbabilityTheory
