/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Integration

/-!
# Compound Poisson blocks

A *block* is a pair `(N, (X_k)_{k ∈ ℕ})` with `N ~ Po(λ)` and `X_k` i.i.d. of law `ν`, independent
of `N`; its law is `Po(λ) ⊗ ν^{⊗ℕ}`. Only the marks `X_k` with `k < N` matter. A finite family
of independent blocks with rates `r_C` is the canonical representation of a compound Poisson sum
(the same blocks as in Panchenko's construction of Poisson processes). This file computes the
expectations used for the diluted spin glass models (Talagrand, Section 6.2):

* `lintegral_prod_infinitePi`, `lintegral_fintype_prod_pi`: integrals of products of functions of
  distinct coordinates, for infinite and finite products of probability measures;
* `lintegral_prod_infinitePi_const`, `lintegral_prod_mul_sum_infinitePi_const`: for i.i.d.
  coordinates, `E ∏ h(x_i) = (E h)^{|s|}` and `E (∏ h(x_i)) ∑ g(x_i) = |s| E[h g] (E h)^{|s| - 1}`;
* `lintegral_comp_sum_pi_poissonMeasure`: the total count of independent Poisson counts is Poisson;
* `lintegral_mul_prod_pi_poisson_infinitePi`, `lintegral_mul_prod_mul_sum_pi_poisson_infinitePi`:
  the same two functionals for a family of blocks, weighted by a function of the total count;
* `measure_exists_count_ne_zero_le`: a union bound for the event that some block of a family is
  nonempty.

All integrals are lower Lebesgue integrals, so no integrability hypothesis is needed.
-/

@[expose] public section

open Finset MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

section Products

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The integral of a product of functions of distinct coordinates under an infinite product of
probability measures is the product of the integrals. -/
theorem lintegral_prod_infinitePi (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) {φ : ∀ i, X i → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i)) :
    ∫⁻ x, ∏ i ∈ s, φ i (x i) ∂Measure.infinitePi μ = ∏ i ∈ s, ∫⁻ y, φ i y ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ (iIndepFun_infinitePi hφ)
    fun i => (hφ i).comp (measurable_pi_apply i)]
  exact prod_congr rfl fun i _ => (measurePreserving_eval_infinitePi μ i).lintegral_comp (hφ i)

/-- The integral of a product of functions of distinct coordinates under a finite product of
probability measures is the product of the integrals. -/
theorem lintegral_fintype_prod_pi [Fintype ι] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {φ : ∀ i, X i → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i)) :
    ∫⁻ x, ∏ i, φ i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, φ i y ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ _
    (iIndepFun_pi fun i => (hφ i).aemeasurable) fun i => (hφ i).comp (measurable_pi_apply i)]
  exact prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hφ i)

end Products

section IID

variable {ι T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]

/-- For i.i.d. coordinates, `E[∏_{i ∈ s} h(x_i)] = (E h)^{|s|}`. -/
theorem lintegral_prod_infinitePi_const (s : Finset ι) {h : T → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, ∏ i ∈ s, h (x i) ∂Measure.infinitePi (fun _ : ι => ν) = (∫⁻ y, h y ∂ν) ^ s.card := by
  rw [lintegral_prod_infinitePi (fun _ : ι => ν) s (φ := fun _ => h) fun _ => hh, prod_const]

/-- For i.i.d. coordinates,
`E[(∏_{i ∈ s} h(x_i)) (∑_{i ∈ s} g(x_i))] = |s| E[h g] (E h)^{|s| - 1}`. -/
theorem lintegral_prod_mul_sum_infinitePi_const (s : Finset ι)
    {g h : T → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ x, (∏ i ∈ s, h (x i)) * ∑ i ∈ s, g (x i) ∂Measure.infinitePi (fun _ : ι => ν) =
      s.card * (∫⁻ y, h y * g y ∂ν) * (∫⁻ y, h y ∂ν) ^ (s.card - 1) := by
  classical
  have hexp : ∀ x : ι → T, (∏ i ∈ s, h (x i)) * ∑ i ∈ s, g (x i) =
      ∑ j ∈ s, ∏ i ∈ s, h (x i) * (if i = j then g (x i) else 1) := fun x => by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [prod_mul_distrib, prod_ite_eq' s j]
    simp [hj]
  have hφ : ∀ i j : ι, Measurable fun y : T => h y * (if i = j then g y else 1) := fun i j => by
    by_cases hij : i = j
    · simpa [hij] using (show Measurable fun y => h y * g y from hh.mul hg)
    · simpa [hij] using hh
  simp_rw [hexp]
  rw [lintegral_finsetSum (f := fun j (x : ι → T) => ∏ i ∈ s, h (x i) *
    (if i = j then g (x i) else 1)) _ fun j _ => Finset.measurable_prod _ fun i _ =>
    (hφ i j).comp (measurable_pi_apply i)]
  have hj : ∀ j ∈ s, ∫⁻ x, ∏ i ∈ s, h (x i) * (if i = j then g (x i) else 1)
      ∂Measure.infinitePi (fun _ : ι => ν) =
        (∫⁻ y, h y * g y ∂ν) * (∫⁻ y, h y ∂ν) ^ (s.card - 1) := fun j hj => by
    rw [lintegral_prod_infinitePi (fun _ : ι => ν) s
      (φ := fun i y => h y * (if i = j then g y else 1)) fun i => hφ i j,
      ← mul_prod_erase s _ hj,
      prod_congr rfl (g := fun _ => ∫⁻ y, h y ∂ν) fun i hi => by simp [ne_of_mem_erase hi],
      prod_const, card_erase_of_mem hj]
    simp
  rw [sum_congr rfl hj, sum_const, nsmul_eq_mul, mul_assoc]

end IID

section CompoundPoisson

variable {M T : Type*} [Fintype M] [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
  (r : M → ℝ≥0)

/-- The total count of independent Poisson counts is Poisson, as a change of variables for
integrals. -/
theorem lintegral_comp_sum_pi_poissonMeasure (F : ℕ → ℝ≥0∞) :
    ∫⁻ n, F (∑ C, n C) ∂Measure.pi (fun C : M => poissonMeasure (r C)) =
      ∫⁻ m, F m ∂poissonMeasure (∑ C, r C) := by
  have hlaw : HasLaw (fun n : M → ℕ => ∑ C, n C) (poissonMeasure (∑ C, r C))
      (Measure.pi fun C : M => poissonMeasure (r C)) :=
    iIndepFun.hasLaw_fun_sum_poissonMeasure (X := fun C (n : M → ℕ) => n C)
      (iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id)
      fun C => (measurePreserving_eval (fun C => poissonMeasure (r C)) C).hasLaw
  exact hlaw.lintegral_comp (measurable_from_nat (f := F)).aemeasurable

/-- **Compound Poisson blocks, product functional.** For independent blocks `(N_C, (X_{C,k})_k)`
with `N_C ~ Po(r_C)` and i.i.d. marks of law `ν`,
`E[F(∑ N_C) ∏_C ∏_{k < N_C} h(X_{C,k})] = E[F(N) (E h)^N]` with `N ~ Po(∑ r_C)`. -/
theorem lintegral_mul_prod_pi_poisson_infinitePi (F : ℕ → ℝ≥0∞) {h : T → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ ω, F (∑ C, (ω C).1) * ∏ C, ∏ k ∈ range (ω C).1, h ((ω C).2 k)
        ∂Measure.pi (fun C : M => (poissonMeasure (r C)).prod
          (Measure.infinitePi fun _ : ℕ => ν)) =
      ∫⁻ m, F m * (∫⁻ y, h y ∂ν) ^ m ∂poissonMeasure (∑ C, r C) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℕ (ℕ → T) M
    (fun C => poissonMeasure (r C)) (fun _ => Measure.infinitePi fun _ : ℕ => ν)
  rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hsymm : ∀ z : (M → ℕ) × (M → ℕ → T),
      (MeasurableEquiv.arrowProdEquivProdArrow ℕ (ℕ → T) M).symm z = fun C => (z.1 C, z.2 C) :=
    fun z => rfl
  simp only [hsymm]
  have hblock : ∀ n : M → ℕ, Measurable fun t : M → ℕ → T =>
      ∏ C, ∏ k ∈ range (n C), h (t C k) := fun n =>
    Finset.measurable_prod _ fun C _ => Finset.measurable_prod _ fun k _ =>
      hh.comp ((measurable_pi_apply k).comp (measurable_pi_apply C))
  rw [lintegral_prod _ (measurable_from_prod_countable_right fun n => by
    dsimp only; exact (hblock n).const_mul _).aemeasurable]
  have hin : ∀ n : M → ℕ, ∫⁻ t, F (∑ C, n C) * ∏ C, ∏ k ∈ range (n C), h (t C k)
      ∂Measure.pi (fun _ : M => Measure.infinitePi fun _ : ℕ => ν) =
        F (∑ C, n C) * (∫⁻ y, h y ∂ν) ^ (∑ C, n C) := fun n => by
    rw [lintegral_const_mul _ (hblock n), lintegral_fintype_prod_pi _
      (φ := fun C (x : ℕ → T) => ∏ k ∈ range (n C), h (x k)) fun C =>
        Finset.measurable_prod _ fun k _ => hh.comp (measurable_pi_apply k)]
    simp_rw [lintegral_prod_infinitePi_const ν _ hh, card_range, prod_pow_eq_pow_sum]
  exact (lintegral_congr fun n => hin n).trans
    (lintegral_comp_sum_pi_poissonMeasure r fun m => F m * (∫⁻ y, h y ∂ν) ^ m)

/-- **Compound Poisson blocks, sum functional.** For independent blocks `(N_C, (X_{C,k})_k)` with
`N_C ~ Po(r_C)` and i.i.d. marks of law `ν`,
`E[F(∑ N_C) (∏_{C,k} h(X_{C,k})) ∑_{C,k} g(X_{C,k})] = E[F(N) N E[h g] (E h)^{N - 1}]` with
`N ~ Po(∑ r_C)`. -/
theorem lintegral_mul_prod_mul_sum_pi_poisson_infinitePi (F : ℕ → ℝ≥0∞)
    {g h : T → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ ω, F (∑ C, (ω C).1) * (∏ C, ∏ k ∈ range (ω C).1, h ((ω C).2 k)) *
        ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k)
        ∂Measure.pi (fun C : M => (poissonMeasure (r C)).prod
          (Measure.infinitePi fun _ : ℕ => ν)) =
      ∫⁻ m, F m * m * (∫⁻ y, h y * g y ∂ν) * (∫⁻ y, h y ∂ν) ^ (m - 1)
        ∂poissonMeasure (∑ C, r C) := by
  classical
  have hmp := measurePreserving_arrowProdEquivProdArrow ℕ (ℕ → T) M
    (fun C => poissonMeasure (r C)) (fun _ => Measure.infinitePi fun _ : ℕ => ν)
  rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hsymm : ∀ z : (M → ℕ) × (M → ℕ → T),
      (MeasurableEquiv.arrowProdEquivProdArrow ℕ (ℕ → T) M).symm z = fun C => (z.1 C, z.2 C) :=
    fun z => rfl
  simp only [hsymm]
  have hmeas : ∀ (φ : T → ℝ≥0∞), Measurable φ → ∀ (C : M) (m : ℕ),
      Measurable fun x : ℕ → T => ∏ k ∈ range m, φ (x k) :=
    fun φ hφ C m => Finset.measurable_prod _ fun k _ => hφ.comp (measurable_pi_apply k)
  have hmeas' : ∀ (C : M) (m : ℕ), Measurable fun x : ℕ → T => ∑ k ∈ range m, g (x k) :=
    fun C m => Finset.measurable_sum _ fun k _ => hg.comp (measurable_pi_apply k)
  have hP : ∀ n : M → ℕ, Measurable fun t : M → ℕ → T => ∏ C, ∏ k ∈ range (n C), h (t C k) :=
    fun n => Finset.measurable_prod _ fun C _ => (hmeas h hh C (n C)).comp (measurable_pi_apply C)
  have hS : ∀ n : M → ℕ, Measurable fun t : M → ℕ → T => ∑ C, ∑ k ∈ range (n C), g (t C k) :=
    fun n => Finset.measurable_sum _ fun C _ => (hmeas' C (n C)).comp (measurable_pi_apply C)
  have hblock : ∀ n : M → ℕ, Measurable fun t : M → ℕ → T =>
      (∏ C, ∏ k ∈ range (n C), h (t C k)) * ∑ C, ∑ k ∈ range (n C), g (t C k) :=
    fun n => (hP n).mul (hS n)
  rw [lintegral_prod _ (measurable_from_prod_countable_right fun n => by
    dsimp only; exact ((hP n).const_mul _).mul (hS n)).aemeasurable]
  set a := ∫⁻ y, h y ∂ν
  set b := ∫⁻ y, h y * g y ∂ν
  have hin : ∀ n : M → ℕ, ∫⁻ t, F (∑ C, n C) * (∏ C, ∏ k ∈ range (n C), h (t C k)) *
      ∑ C, ∑ k ∈ range (n C), g (t C k)
      ∂Measure.pi (fun _ : M => Measure.infinitePi fun _ : ℕ => ν) =
        F (∑ C, n C) * (∑ C, n C : ℕ) * b * a ^ (∑ C, n C - 1) := fun n => by
    simp_rw [mul_assoc]
    rw [lintegral_const_mul _ (hblock n)]
    have hdist : ∀ t : M → ℕ → T, (∏ C, ∏ k ∈ range (n C), h (t C k)) *
        ∑ C, ∑ k ∈ range (n C), g (t C k) =
          ∑ C, (∏ C, ∏ k ∈ range (n C), h (t C k)) * ∑ k ∈ range (n C), g (t C k) :=
      fun t => mul_sum _ _ _
    simp_rw [hdist]
    rw [lintegral_finsetSum (f := fun C (t : M → ℕ → T) => (∏ C, ∏ k ∈ range (n C), h (t C k)) *
      ∑ k ∈ range (n C), g (t C k)) _ fun C _ => (hP n).mul
        ((hmeas' C (n C)).comp (measurable_pi_apply C))]
    have hC : ∀ C, ∫⁻ t, (∏ C, ∏ k ∈ range (n C), h (t C k)) * ∑ k ∈ range (n C), g (t C k)
        ∂Measure.pi (fun _ : M => Measure.infinitePi fun _ : ℕ => ν) =
          n C * b * a ^ (∑ C, n C - 1) := fun C => by
      have hprod : ∀ t : M → ℕ → T, (∏ C, ∏ k ∈ range (n C), h (t C k)) *
          ∑ k ∈ range (n C), g (t C k) = ∏ C', (fun C' (x : ℕ → T) =>
            (∏ k ∈ range (n C'), h (x k)) *
              (if C' = C then ∑ k ∈ range (n C'), g (x k) else 1)) C' (t C') := fun t => by
        rw [prod_mul_distrib, prod_ite_eq' univ C]
        simp
      simp_rw [hprod]
      have hψ : ∀ C', Measurable fun x : ℕ → T => (∏ k ∈ range (n C'), h (x k)) *
          (if C' = C then ∑ k ∈ range (n C'), g (x k) else 1) := fun C' => by
        by_cases hC' : C' = C
        · subst hC'; simp only [↓reduceIte]; exact (hmeas h hh C' (n C')).mul (hmeas' C' (n C'))
        · simpa [hC'] using hmeas h hh C' (n C')
      rw [lintegral_fintype_prod_pi _ (φ := fun C' (x : ℕ → T) => (∏ k ∈ range (n C'), h (x k)) *
        (if C' = C then ∑ k ∈ range (n C'), g (x k) else 1)) hψ]
      rw [← mul_prod_erase univ _ (mem_univ C)]
      simp only [↓reduceIte]
      rw [lintegral_prod_mul_sum_infinitePi_const ν _ hg hh, card_range,
        prod_congr rfl (g := fun C' => a ^ n C') fun C' hC' => by
          simp only [ne_of_mem_erase hC', ↓reduceIte, mul_one]
          rw [lintegral_prod_infinitePi_const ν _ hh, card_range]]
      rcases Nat.eq_zero_or_pos (n C) with h0 | hpos
      · simp [h0]
      · rw [prod_pow_eq_pow_sum, mul_assoc, ← pow_add]
        congr 2
        rw [← add_sum_erase univ _ (mem_univ C)]
        omega
    rw [sum_congr rfl fun C _ => hC C, ← sum_mul, ← sum_mul, ← Nat.cast_sum]
    ring
  exact (lintegral_congr fun n => hin n).trans
    (lintegral_comp_sum_pi_poissonMeasure r fun m => F m * m * b * a ^ (m - 1))

/-- **Union bound for active blocks.** The probability that some block of a family `𝒞` has a
nonzero count is at most the sum of the rates. -/
theorem measure_exists_count_ne_zero_le (𝒞 : Finset M) :
    Measure.pi (fun C : M => (poissonMeasure (r C)).prod (Measure.infinitePi fun _ : ℕ => ν))
        {ω | ∃ C ∈ 𝒞, (ω C).1 ≠ 0} ≤ ∑ C ∈ 𝒞, (r C : ℝ≥0∞) := by
  have hset : {ω : M → ℕ × (ℕ → T) | ∃ C ∈ 𝒞, (ω C).1 ≠ 0} =
      ⋃ C ∈ 𝒞, (fun ω : M → ℕ × (ℕ → T) => ω C) ⁻¹' (Prod.fst ⁻¹' {0}ᶜ) := by
    ext ω; simp
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans (sum_le_sum fun C _ => ?_)
  rw [← Measure.map_apply (measurable_pi_apply C)
    (measurable_fst (measurableSet_singleton 0).compl),
    (measurePreserving_eval _ C).map_eq, ← Measure.map_apply measurable_fst
      (measurableSet_singleton 0).compl, Measure.map_fst_prod, measure_univ, one_smul]
  exact poissonMeasure_ne_zero_le (r C)

/-- **Compound Poisson blocks, real form.** For independent blocks `(N_C, (X_{C,k})_k)` with
`N_C ~ Po(r_C)` and i.i.d. marks of law `ν`, and `Λ = ∑ r_C`,
`E[(a + b ∑ N_C) (∏_{C,k} h(X_{C,k})) ∑_{C,k} g(X_{C,k})]
  = (a + b (1 + Λ E h)) Λ E[h g] exp (Λ (E h - 1))`
for `a, b ≥ 0` and nonnegative `g, h` with `h` and `h g` integrable. -/
theorem lintegral_ofReal_affine_mul_prod_mul_sum_pi_poisson_infinitePi {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) {g h : T → ℝ} (hgm : Measurable g) (hhm : Measurable h) (hg : ∀ y, 0 ≤ g y)
    (hh : ∀ y, 0 ≤ h y) (hhi : Integrable h ν) (hhgi : Integrable (fun y => h y * g y) ν) :
    ∫⁻ ω, ENNReal.ofReal ((a + b * ∑ C, (ω C).1) *
        (∏ C, ∏ k ∈ range (ω C).1, h ((ω C).2 k)) * ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k))
        ∂Measure.pi (fun C : M => (poissonMeasure (r C)).prod
          (Measure.infinitePi fun _ : ℕ => ν)) =
      ENNReal.ofReal ((a + b * (1 + (∑ C, r C : ℝ≥0) * ∫ y, h y ∂ν)) * (∑ C, r C : ℝ≥0) *
        (∫ y, h y * g y ∂ν) * exp ((∑ C, r C : ℝ≥0) * ((∫ y, h y ∂ν) - 1))) := by
  have hrw : ∀ ω : M → ℕ × (ℕ → T), ENNReal.ofReal ((a + b * ∑ C, (ω C).1) *
      (∏ C, ∏ k ∈ range (ω C).1, h ((ω C).2 k)) * ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k)) =
      ENNReal.ofReal (a + b * (∑ C, (ω C).1 : ℕ)) *
        (∏ C, ∏ k ∈ range (ω C).1, ENNReal.ofReal (h ((ω C).2 k))) *
        ∑ C, ∑ k ∈ range (ω C).1, ENNReal.ofReal (g ((ω C).2 k)) := fun ω => by
    have h1 : 0 ≤ a + b * ((∑ C, (ω C).1 : ℕ) : ℝ) := by positivity
    have h2 : 0 ≤ ∏ C, ∏ k ∈ range (ω C).1, h ((ω C).2 k) :=
      prod_nonneg fun _ _ => prod_nonneg fun _ _ => hh _
    rw [ENNReal.ofReal_mul (mul_nonneg h1 h2), ENNReal.ofReal_mul h1,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => prod_nonneg fun _ _ => hh _,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => hg _]
    simp_rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => hh _,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => hg _]
  simp_rw [hrw]
  rw [lintegral_mul_prod_mul_sum_pi_poisson_infinitePi ν r
    (fun m => ENNReal.ofReal (a + b * (m : ℕ))) (g := fun y => ENNReal.ofReal (g y))
    (h := fun y => ENNReal.ofReal (h y)) (ENNReal.measurable_ofReal.comp hgm)
    (ENNReal.measurable_ofReal.comp hhm)]
  set Λ : ℝ≥0 := ∑ C, r C
  set U := ∫ y, h y * g y ∂ν
  set V := ∫ y, h y ∂ν
  have hU : ∫⁻ y, ENNReal.ofReal (h y) * ENNReal.ofReal (g y) ∂ν = ENNReal.ofReal U := by
    simp_rw [← ENNReal.ofReal_mul (hh _)]
    exact (ofReal_integral_eq_lintegral_ofReal hhgi
      (ae_of_all _ fun y => mul_nonneg (hh y) (hg y))).symm
  have hV : ∫⁻ y, ENNReal.ofReal (h y) ∂ν = ENNReal.ofReal V :=
    (ofReal_integral_eq_lintegral_ofReal hhi (ae_of_all _ hh)).symm
  have hU0 : 0 ≤ U := integral_nonneg fun y => mul_nonneg (hh y) (hg y)
  have hV0 : 0 ≤ V := integral_nonneg hh
  rw [hU, hV]
  have hint : ∀ m : ℕ, ENNReal.ofReal (a + b * m) * (m : ℝ≥0∞) * ENNReal.ofReal U *
      ENNReal.ofReal V ^ (m - 1) =
      ENNReal.ofReal (U * (a * (m * V ^ (m - 1)) + b * (m ^ 2 * V ^ (m - 1)))) := fun m => by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hV0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp_rw [hint]
  have hI : Integrable (fun m : ℕ => U * (a * (m * V ^ (m - 1)) + b * (m ^ 2 * V ^ (m - 1))))
      (poissonMeasure Λ) :=
    (((integrable_mul_pow_sub_one_poissonMeasure Λ V).const_mul a).add
      ((integrable_sq_mul_pow_sub_one_poissonMeasure Λ V).const_mul b)).const_mul U
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun m => by positivity),
    integral_const_mul, integral_add ((integrable_mul_pow_sub_one_poissonMeasure Λ V).const_mul a)
      ((integrable_sq_mul_pow_sub_one_poissonMeasure Λ V).const_mul b),
    integral_const_mul, integral_const_mul, integral_mul_pow_sub_one_poissonMeasure,
    integral_sq_mul_pow_sub_one_poissonMeasure]
  congr 1; ring

end CompoundPoisson

end ProbabilityTheory
