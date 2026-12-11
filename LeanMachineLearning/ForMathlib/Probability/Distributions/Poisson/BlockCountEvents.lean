/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Group.Arithmetic

/-!
# Rare events for independent Poisson blocks

For a finite family of independent blocks `(N_C, (X_{C,k})_k)` with `N_C ~ Po(r_C)` (the
product measure `Measure.pi fun C => Po(r_C) ⊗ ν^ℕ`), the first-order union bound
`P(∃ C ∈ 𝒞, N_C ≠ 0) ≤ ∑ r_C` is `measure_exists_count_ne_zero_le`.  This file adds the two
second-order bounds used for the rare events of Talagrand's cavity method (Section 6.4, (6.79)):

* `ProbabilityTheory.poissonMeasure_two_le_le`: `P(N ≥ 2) ≤ λ²`;
* `ProbabilityTheory.measure_exists_count_two_le_le`: `P(∃ C ∈ 𝒞, N_C ≥ 2) ≤ ∑ r_C²`;
* `ProbabilityTheory.measure_pair_count_ne_zero_le`: for `C ≠ C'`,
  `P(N_C ≠ 0, N_{C'} ≠ 0) ≤ r_C r_{C'}` (independence of blocks).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.25), (6.79).
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- **`P(N ≥ 2) ≤ λ²`** for `N ~ Po(λ)`: by the Chen–Stein identity twice. -/
theorem poissonMeasure_two_le_le (r : ℝ≥0) : poissonMeasure r {n | 2 ≤ n} ≤ r ^ 2 := by
  have hm : MeasurableSet {n : ℕ | 2 ≤ n} := MeasurableSet.of_discrete
  calc poissonMeasure r {n | 2 ≤ n}
      = ∫⁻ n, ({n : ℕ | 2 ≤ n}).indicator 1 n ∂poissonMeasure r :=
        (lintegral_indicator_one hm).symm
    _ ≤ ∫⁻ n, n * ({n : ℕ | 2 ≤ n}).indicator 1 n ∂poissonMeasure r :=
        lintegral_mono fun n => by
          by_cases h : 2 ≤ n
          · have : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
            simpa [h] using this
          · simp [h]
    _ = r * ∫⁻ n, ({n : ℕ | 2 ≤ n}).indicator 1 (n + 1) ∂poissonMeasure r :=
        lintegral_mul_poissonMeasure r _
    _ ≤ r * ∫⁻ n, ({0}ᶜ : Set ℕ).indicator 1 n ∂poissonMeasure r := by
        gcongr with n
        rcases n with _ | n <;> simp
    _ ≤ r * r := by
        gcongr
        rw [lintegral_indicator_one (measurableSet_singleton 0).compl]
        exact poissonMeasure_ne_zero_le r
    _ = (r : ℝ≥0∞) ^ 2 := by rw [sq]

variable {M T : Type*} [Fintype M] [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
  (r : M → ℝ≥0)

/-- **Union bound for blocks with two or more terms.** -/
theorem measure_exists_count_two_le_le (𝒞 : Finset M) :
    Measure.pi (fun C : M => (poissonMeasure (r C)).prod (Measure.infinitePi fun _ : ℕ => ν))
        {ω | ∃ C ∈ 𝒞, 2 ≤ (ω C).1} ≤ ∑ C ∈ 𝒞, (r C : ℝ≥0∞) ^ 2 := by
  have hset : {ω : M → ℕ × (ℕ → T) | ∃ C ∈ 𝒞, 2 ≤ (ω C).1} =
      ⋃ C ∈ 𝒞, (fun ω : M → ℕ × (ℕ → T) => ω C) ⁻¹' (Prod.fst ⁻¹' {n | 2 ≤ n}) := by
    ext ω; simp
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans (sum_le_sum fun C _ => ?_)
  rw [← Measure.map_apply (measurable_pi_apply C)
    (measurable_fst (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | 2 ≤ n})),
    (measurePreserving_eval _ C).map_eq, ← Measure.map_apply measurable_fst
      (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | 2 ≤ n}), Measure.map_fst_prod,
    measure_univ, one_smul]
  exact poissonMeasure_two_le_le (r C)

/-- **Two active blocks.** For `C ≠ C'`, the probability that both blocks have a nonzero count is
at most `r C * r C'`: the blocks are independent. -/
theorem measure_pair_count_ne_zero_le {C C' : M} (h : C ≠ C') :
    Measure.pi (fun C : M => (poissonMeasure (r C)).prod (Measure.infinitePi fun _ : ℕ => ν))
        {ω | (ω C).1 ≠ 0 ∧ (ω C').1 ≠ 0} ≤ r C * r C' := by
  classical
  set P := Measure.pi (fun C : M => (poissonMeasure (r C)).prod
    (Measure.infinitePi fun _ : ℕ => ν))
  have : ∀ C : M, IsProbabilityMeasure
      ((poissonMeasure (r C)).prod (Measure.infinitePi fun _ : ℕ => ν)) := fun C => inferInstance
  have hind := iIndepFun_pi (μ := fun C : M => (poissonMeasure (r C)).prod
    (Measure.infinitePi fun _ : ℕ => ν)) (X := fun _ : M => (Prod.fst : ℕ × (ℕ → T) → ℕ))
    (fun C => measurable_fst.aemeasurable)
  have key := hind.measure_inter_preimage_eq_mul ({C, C'} : Finset M)
    (sets := fun _ => ({0}ᶜ : Set ℕ)) (fun _ _ => (measurableSet_singleton 0).compl)
  have hset : {ω : M → ℕ × (ℕ → T) | (ω C).1 ≠ 0 ∧ (ω C').1 ≠ 0} =
      ⋂ i ∈ ({C, C'} : Finset M), (fun ω : M → ℕ × (ℕ → T) => (ω i).1) ⁻¹' ({0}ᶜ : Set ℕ) := by
    ext ω; simp
  rw [hset, key, prod_pair h]
  have hone : ∀ i, P ((fun ω : M → ℕ × (ℕ → T) => (ω i).1) ⁻¹' ({0}ᶜ : Set ℕ)) ≤ r i := by
    intro i
    have h1 := measure_exists_count_ne_zero_le ν r {i}
    have h2 : (fun ω : M → ℕ × (ℕ → T) => (ω i).1) ⁻¹' ({0}ᶜ : Set ℕ) =
        {ω | ∃ C ∈ ({i} : Finset M), (ω C).1 ≠ 0} := by ext ω; simp
    rw [h2]
    simpa using h1
  exact mul_le_mul' (hone C) (hone C')

/-- **`E[R ∑_{j ≤ R} g(X_j)] = E R² E g`** for the compound Poisson variables of independent blocks:
`R = ∑ N_C` is the total count and `∑_{C,k < N_C} g(X_{C,k})` the sum of a nonnegative measurable
`g` over all marks (Talagrand (6.81)–(6.82), the step `E[r ∑_{j ≤ r} e^{2 S_j}] = E r² E e^{2S}`).
Here `E R² = Λ + Λ²` with `Λ = ∑ r_C`. -/
theorem lintegral_ofReal_card_mul_sum_pi_poisson_infinitePi {g : T → ℝ} (hg : Measurable g)
    (hg0 : ∀ y, 0 ≤ g y) (hgi : Integrable g ν) :
    ∫⁻ ω, ENNReal.ofReal ((∑ C, (ω C).1 : ℕ) * ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k))
        ∂Measure.pi (fun C : M => (poissonMeasure (r C)).prod
          (Measure.infinitePi fun _ : ℕ => ν)) =
      ENNReal.ofReal (((∑ C, r C : ℝ≥0) + (∑ C, r C : ℝ≥0) ^ 2) * ∫ y, g y ∂ν) := by
  have h := lintegral_ofReal_affine_mul_prod_mul_sum_pi_poisson_infinitePi ν r (a := 0) (b := 1)
    le_rfl zero_le_one hg (h := fun _ => 1) measurable_const hg0 (fun _ => zero_le_one)
    (integrable_const 1) (by simpa using hgi)
  simp only [zero_add, one_mul, prod_const_one, integral_const, probReal_univ, one_smul, mul_one,
    sub_self, mul_zero, Real.exp_zero] at h
  rw [h]
  congr 1
  ring

/-- **Real form of `E[R ∑ g(X_j)] = (Λ + Λ²) E g`.** For a nonnegative integrable measurable `g`,
the random variable `R ∑_C ∑_{k < N_C} g(X_{C,k})` is integrable with expectation
`(Λ + Λ²) ∫ g dν`. -/
theorem integrable_and_integral_card_mul_sum_pi_poisson_infinitePi {g : T → ℝ}
    (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y) (hgi : Integrable g ν) :
    Integrable (fun ω : M → ℕ × (ℕ → T) => ((∑ C, (ω C).1 : ℕ) : ℝ) *
        ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k))
      (Measure.pi (fun C : M => (poissonMeasure (r C)).prod
        (Measure.infinitePi fun _ : ℕ => ν))) ∧
    ∫ ω, ((∑ C, (ω C).1 : ℕ) : ℝ) * ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k)
        ∂Measure.pi (fun C : M => (poissonMeasure (r C)).prod
          (Measure.infinitePi fun _ : ℕ => ν)) =
      ((∑ C, r C : ℝ≥0) + (∑ C, r C : ℝ≥0) ^ 2) * ∫ y, g y ∂ν := by
  set P := Measure.pi (fun C : M => (poissonMeasure (r C)).prod
    (Measure.infinitePi fun _ : ℕ => ν))
  have hm : Measurable fun ω : M → ℕ × (ℕ → T) => ((∑ C, (ω C).1 : ℕ) : ℝ) *
      ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k) := by
    refine (measurable_from_top.comp (Finset.measurable_sum _ fun C _ =>
      measurable_fst.comp (measurable_pi_apply C))).mul (Finset.measurable_sum _ fun C _ => ?_)
    exact measurable_sum_range (f := fun k (ω : M → ℕ × (ℕ → T)) => g ((ω C).2 k))
      (fun k => hg.comp ((measurable_pi_apply k).comp
        (measurable_snd.comp (measurable_pi_apply C))))
      (measurable_fst.comp (measurable_pi_apply C))
  have hnn : ∀ ω : M → ℕ × (ℕ → T), 0 ≤ ((∑ C, (ω C).1 : ℕ) : ℝ) *
      ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k) := fun ω =>
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun C _ => sum_nonneg fun k _ => hg0 _)
  have hl := lintegral_ofReal_card_mul_sum_pi_poisson_infinitePi ν r hg hg0 hgi
  have hfin : ∫⁻ ω, ENNReal.ofReal (((∑ C, (ω C).1 : ℕ) : ℝ) *
      ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k)) ∂P ≠ ∞ := by rw [hl]; exact ENNReal.ofReal_ne_top
  have hI : Integrable (fun ω : M → ℕ × (ℕ → T) => ((∑ C, (ω C).1 : ℕ) : ℝ) *
      ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k)) P :=
    ⟨hm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]; exact lt_top_iff_ne_top.2 hfin⟩
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable, hl,
    ENNReal.toReal_ofReal]
  exact mul_nonneg (by positivity) (integral_nonneg hg0)

end ProbabilityTheory
