/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.DilutedPressureCavityEstimate
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.DilutedPressureUnary
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricPressureLimit
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCostBound
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FunctionalOrderParameter

/-!
# The free energy of the diluted model and its limit (Talagrand's Theorems 6.4.8 and 6.4.13)

From the increment estimate (6.107) of `DilutedPressureCavityEstimate` the free energies
`u_N = N p_N(γ)` satisfy `|u_{N+1} - u_N - p(γ)| ≤ C / √N`, so `u_N` is within a constant plus
`2 C √N` of `N p(γ)` (Theorem 6.4.8, with the rate `N^{-1/2}` of the increment estimate, and the
initial term `|u_{q+2} - (q + 2) p(γ)|` that the book omits). Together with the Cauchy estimate
of `ReplicaSymmetricPressureLimit` (the limit exists with rate `K / N`) the limit is `p(γ)` of
(6.105) (Theorem 6.4.13). The statement is unconditional apart from the book's smallness
conditions (6.10), (6.66) and the slot invariance `hperm` of the law of `θ`: the fixed points of
`T_t` come from Theorem 6.3.1 and the replica symmetric cost bound from Theorem 6.4.1.

## Main declarations

* `SpinGlasses.exists_abs_mul_sub_le_sqrt`: Theorem 6.4.8, `|N p_N - N p| ≤ c + C √N`, given
  the cost bound of Theorem 6.4.1 and a family of fixed points.
* `SpinGlasses.exists_replicaSymmetricCost_le_and_fixedPoints`: that cost bound and family, derived
  from (6.10), (6.66) and the slot invariance.
* `SpinGlasses.exists_abs_sub_dilutedPressureFormula_le_of_slot_invariant`,
  `SpinGlasses.exists_abs_mul_sub_le_sqrt_of_slot_invariant`: Lemma 6.4.9 (6.107) and Theorem
  6.4.8 under the book's hypotheses only, for any fixed point `μ` of `T_γ`.
* `SpinGlasses.exists_tendsto_dilutedPressure_eq_dilutedPressureFormula`: Theorem 6.4.13,
  `p_N(γ) → p(γ)` of (6.105) with `|p_N(γ) - p(γ)| ≤ K / N`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorems 6.4.8, 6.4.13.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {q : ℕ}

/-- **Theorem 6.4.8** (with the rate `N^{-1/2}` of (6.107)). Under the hypotheses of
`exists_abs_sub_dilutedPressureFormula_le`, `|N p_N(γ) - N p(γ)| ≤ c + 2 C √N` for `N ≥ q + 2`,
`c = |(q + 2) p_{q+2}(γ) - (q + 2) p(γ)|`. -/
theorem exists_abs_mul_sub_le_sqrt {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    {γ₀ : ℝ} (h610 : 16 * γ₀ * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1) {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁)
    (hcost : ∀ (N k : ℕ) (γ : ℝ≥0), (γ : ℝ) ≤ γ₀ → q + 1 ≤ N →
      replicaSymmetricCost θ ν γ N k ≤ K₁ * (k : ℝ) ^ 3 / N)
    (μ : ℝ≥0 → Measure ℝ) (hμp : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → IsProbabilityMeasure (μ t))
    (hμ : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → μ t (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → dilutedFieldOperator θ ν t (μ t) = μ t)
    (hq : 1 ≤ q) {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ : (γ : ℝ) ≤ γ₀) :
    ∃ C : ℝ, ∀ N : ℕ, q + 2 ≤ N →
      |N * dilutedPressure (Fin N) (q + 1) θ ν γ - N * dilutedPressureFormula θ ν γ (μ γ)| ≤
        |((q + 2 : ℕ) : ℝ) * dilutedPressure (Fin (q + 2)) (q + 1) θ ν γ -
          ((q + 2 : ℕ) : ℝ) * dilutedPressureFormula θ ν γ (μ γ)| + 2 * C * √N := by
  obtain ⟨C, hC⟩ := exists_abs_sub_dilutedPressureFormula_le hθm hSm hθ hU hperm h610 hK₁ hcost μ
    hμp hμ hfix hq hγ0 hγ
  refine ⟨C, fun N hN => ?_⟩
  have h := norm_sub_smul_le_sqrt_of_norm_sub_succ_le (E := ℝ)
    (u := fun n : ℕ => (n : ℝ) * dilutedPressure (Fin n) (q + 1) θ ν γ)
    (P := dilutedPressureFormula θ ν γ (μ γ)) (K := C) (n₀ := q + 2) (by omega)
    (fun n hn => by simpa [Real.norm_eq_abs] using hC n hn) N hN
  simpa [Real.norm_eq_abs, smul_eq_mul] using h

/-- **The inputs of Lemma 6.4.9 from the book's hypotheses.** Under (6.10), (6.66) and the
invariance of the law of `θ` under permutations of the slots, Theorem 6.4.1 bounds the replica
symmetric cost by `K₁ k³ / N`, and Theorem 6.3.1 gives a family of fixed points of `T_t`,
`0 < t ≤ γ₀`, carried by `[-1, 1]`, whose member at `γ` is a given fixed point `μ` of `T_γ`. -/
theorem exists_replicaSymmetricCost_le_and_fixedPoints {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    {γ₀ : ℝ≥0} (h610 : 16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (h666 : 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
      (4 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) ≤ 1 / 2)
    (γ : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : dilutedFieldOperator θ ν γ μ = μ) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ (∀ (N k : ℕ) (t : ℝ≥0), (t : ℝ) ≤ γ₀ → q + 1 ≤ N →
        replicaSymmetricCost θ ν t N k ≤ K₁ * (k : ℝ) ^ 3 / N) ∧
      ∃ m : ℝ≥0 → Measure ℝ, m γ = μ ∧ ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ →
        IsProbabilityMeasure (m t) ∧ m t (Set.Icc (-1 : ℝ) 1) = 1 ∧
          dilutedFieldOperator θ ν t (m t) = m t := by
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hU2 : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν :=
    integrable_mul_exp_mul_of_le hSm.aemeasurable (ae_of_all _ hS0) (by norm_num) hU
  obtain ⟨K₁, hK₁⟩ := exists_replicaSymmetricCost_le_div q γ₀ hθm hSm hθ ν hperm hU h610 h666
  refine ⟨max K₁ 0, le_max_right _ _, fun N k t ht hN =>
    (hK₁ N k t (by exact_mod_cast ht) hN).trans (by gcongr; exact le_max_left _ _), ?_⟩
  have hex : ∀ t : ℝ≥0, ∃ m : Measure ℝ, 0 < t → (t : ℝ) ≤ γ₀ →
      IsProbabilityMeasure m ∧ m (Set.Icc (-1 : ℝ) 1) = 1 ∧ dilutedFieldOperator θ ν t m = m :=
    fun t => by
    by_cases h : 0 < t ∧ (t : ℝ) ≤ γ₀
    · obtain ⟨m, hm, -⟩ := existsUnique_dilutedFieldOperator_fixedPoint hθm hθ hSm ν t hU2
        (four_mul_integral_mul_exp_two_le_one hS0 hU h.2 t.2 h610)
      exact ⟨m, fun _ _ => ⟨hm.1.1, hm.1.2, hm.2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose m hm using hex
  refine ⟨Function.update m γ μ, Function.update_self _ _ _, fun t h1 h2 => ?_⟩
  by_cases ht : t = γ
  · subst ht
    simp only [Function.update_self]
    exact ⟨inferInstance, hμ, hfix⟩
  · simp only [Function.update_of_ne ht]
    exact hm t h1 h2

/-- **Lemma 6.4.9 (6.107)** with the rate `N^{-1/2}`, under the book's hypotheses: (6.10),
(6.66) and the invariance of the law of `θ` under permutations of the slots. For every fixed
point `μ` of `T_γ` carried by `[-1, 1]` (Theorem 6.3.1: it exists and is unique), with `p(γ)`
the pressure (6.105) formed with `μ`, `|(M + 1) p_{M+1}(γ) - M p_M(γ) - p(γ)| ≤ C / √M`.
The cost bound of Theorem 6.4.1 and the fixed points at the other rates are derived
(`exists_replicaSymmetricCost_le_and_fixedPoints`). -/
theorem exists_abs_sub_dilutedPressureFormula_le_of_slot_invariant
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    {γ₀ : ℝ≥0} (h610 : 16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (h666 : 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
      (4 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) ≤ 1 / 2)
    (hq : 1 ≤ q) {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ : γ ≤ γ₀) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (hfix : dilutedFieldOperator θ ν γ μ = μ) :
    ∃ C : ℝ, ∀ M : ℕ, q + 2 ≤ M →
      |((M + 1 : ℕ) : ℝ) * dilutedPressure (Fin (M + 1)) (q + 1) θ ν γ -
          M * dilutedPressure (Fin M) (q + 1) θ ν γ - dilutedPressureFormula θ ν γ μ| ≤
        C / √M := by
  obtain ⟨K₁, hK₁, hcost, m, hmγ, hm⟩ := exists_replicaSymmetricCost_le_and_fixedPoints hθm hSm
    hθ hU hperm h610 h666 γ μ hμ hfix
  have h := exists_abs_sub_dilutedPressureFormula_le hθm hSm hθ hU hperm h610 hK₁ hcost m
    (fun t h1 h2 => (hm t h1 h2).1) (fun t h1 h2 => (hm t h1 h2).2.1)
    (fun t h1 h2 => (hm t h1 h2).2.2) hq hγ0 (by exact_mod_cast hγ)
  rwa [hmγ] at h

/-- **Theorem 6.4.8** (with the rate `N^{-1/2}` of (6.107)) under the book's hypotheses (6.10),
(6.66) and the invariance of the law of `θ` under permutations of the slots: for every fixed
point `μ` of `T_γ` carried by `[-1, 1]`, `|N p_N(γ) - N p(γ)| ≤ c + 2 C √N` for `N ≥ q + 2`,
`c = |(q + 2) p_{q+2}(γ) - (q + 2) p(γ)|`, with `p(γ)` the pressure (6.105) formed with `μ`. -/
theorem exists_abs_mul_sub_le_sqrt_of_slot_invariant {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    {γ₀ : ℝ≥0} (h610 : 16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (h666 : 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
      (4 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) ≤ 1 / 2)
    (hq : 1 ≤ q) {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ : γ ≤ γ₀) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (hfix : dilutedFieldOperator θ ν γ μ = μ) :
    ∃ C : ℝ, ∀ N : ℕ, q + 2 ≤ N →
      |N * dilutedPressure (Fin N) (q + 1) θ ν γ - N * dilutedPressureFormula θ ν γ μ| ≤
        |((q + 2 : ℕ) : ℝ) * dilutedPressure (Fin (q + 2)) (q + 1) θ ν γ -
          ((q + 2 : ℕ) : ℝ) * dilutedPressureFormula θ ν γ μ| + 2 * C * √N := by
  obtain ⟨K₁, hK₁, hcost, m, hmγ, hm⟩ := exists_replicaSymmetricCost_le_and_fixedPoints hθm hSm
    hθ hU hperm h610 h666 γ μ hμ hfix
  have h := exists_abs_mul_sub_le_sqrt hθm hSm hθ hU hperm h610 hK₁ hcost m
    (fun t h1 h2 => (hm t h1 h2).1) (fun t h1 h2 => (hm t h1 h2).2.1)
    (fun t h1 h2 => (hm t h1 h2).2.2) hq hγ0 (by exact_mod_cast hγ)
  rwa [hmγ] at h

/-- **Lemma 6.4.9 (6.107).** The mixed-rate cavity expansion has error `C / M` with a
constant uniform in the positive rate `γ ≤ γ₀`. Here the larger system has `M + 1` sites. -/
theorem exists_uniform_abs_dilutedPressure_cavity_sub_le_of_slot_invariant
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    {γ₀ : ℝ≥0} (h610 : 16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (h666 : 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
      (4 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) ≤ 1 / 2)
    (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ≥0, 0 < γ → γ ≤ γ₀ → ∃ μ : Measure ℝ,
      (IsProbabilityMeasure μ ∧ μ (Set.Icc (-1 : ℝ) 1) = 1 ∧
        dilutedFieldOperator θ ν γ μ = μ) ∧
      ∀ M : ℕ, q + 2 ≤ M →
        |((M + 1 : ℕ) : ℝ) * dilutedPressure (Fin (M + 1)) (q + 1) θ ν γ -
          M * dilutedPressure (Fin M) (q + 1) θ ν (γ * ((M : ℝ) - q) / M) - log 2 -
          ∫ m, ∫ z, log (termsCavityAverage (F := Fin m) (fun j => (z j).1)
            fun i => (z i.1).2 i.2) ∂Measure.pi (fun _ : Fin m =>
              (ν.map θ).prod (Measure.pi fun _ : Fin q => μ)) ∂poissonMeasure γ| ≤ C / M := by
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hU2 : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν :=
    integrable_mul_exp_mul_of_le hSm.aemeasurable (ae_of_all _ hS0) (by norm_num) hU
  obtain ⟨μ₀, hμ₀, -⟩ := existsUnique_dilutedFieldOperator_fixedPoint hθm hθ hSm ν 0 hU2
    (by simp)
  have : IsProbabilityMeasure μ₀ := hμ₀.1.1
  obtain ⟨K₁, hK₁, hcost, m, -, hm⟩ := exists_replicaSymmetricCost_le_and_fixedPoints hθm hSm hθ
    hU hperm h610 h666 0 μ₀ hμ₀.1.2 hμ₀.2
  obtain ⟨C, hC0, hC⟩ := exists_uniform_dilutedPressure_cavity_and_increment_le hθm hSm hθ
    hU hperm h610 hK₁ hcost m (fun t h1 h2 => (hm t h1 h2).1)
      (fun t h1 h2 => (hm t h1 h2).2.1) (fun t h1 h2 => (hm t h1 h2).2.2) hq
  refine ⟨C, hC0, fun γ hγ0 hγ => ?_⟩
  have hγ' : (γ : ℝ) ≤ γ₀ := by exact_mod_cast hγ
  exact ⟨m γ, hm γ hγ0 hγ', fun M hM => (hC γ hγ0 hγ' M hM).1⟩

/-- **Theorem 6.4.13.** The error in the pressure formula is bounded by `K / N` with a
single constant for all rates `γ ≤ γ₀`, including zero. For unary clauses (`q = 0`) the
pressure equals (6.105) exactly (`dilutedPressure_eq_dilutedPressureFormula_unary`); for
`p = q + 1 ≥ 2` the cavity comparison applies. The bound is stated for `N ≥ p + 1`. -/
theorem exists_uniform_tendsto_dilutedPressure_eq_dilutedPressureFormula
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    {γ₀ : ℝ≥0} (h610 : 16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (h666 : 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
      (4 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) ≤ 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ γ : ℝ≥0, γ ≤ γ₀ → ∃ μ : Measure ℝ,
      (IsProbabilityMeasure μ ∧ μ (Set.Icc (-1 : ℝ) 1) = 1 ∧
        dilutedFieldOperator θ ν γ μ = μ) ∧
      Tendsto (fun N : ℕ => dilutedPressure (Fin N) (q + 1) θ ν γ) atTop
        (𝓝 (dilutedPressureFormula θ ν γ μ)) ∧
      ∀ N : ℕ, q + 2 ≤ N →
        |dilutedPressure (Fin N) (q + 1) θ ν γ - dilutedPressureFormula θ ν γ μ| ≤ K / N := by
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hU2 : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν :=
    integrable_mul_exp_mul_of_le hSm.aemeasurable (ae_of_all _ hS0) (by norm_num) hU
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨0, le_rfl, fun γ hγ => ?_⟩
    have hγ' : (γ : ℝ) ≤ γ₀ := by exact_mod_cast hγ
    obtain ⟨μ, hμ, -⟩ := existsUnique_dilutedFieldOperator_fixedPoint hθm hθ hSm ν γ hU2 <| by
      refine mul_integral_mul_exp_mul_le_of_le (ae_of_all _ hS0) (by norm_num) hU
        (by positivity) ?_ h610
      push_cast
      gcongr <;> norm_num
    have := hμ.1.1
    have heq (N : ℕ) (hN : 0 < N) :
        dilutedPressure (Fin N) (0 + 1) θ ν γ = dilutedPressureFormula θ ν γ μ := by
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      exact dilutedPressure_eq_dilutedPressureFormula_unary
        (fun s => hθm.comp (measurable_id.prodMk measurable_const)) hSm hθ ν
        (integrable_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) zero_le_two hU2) γ μ
    refine ⟨μ, ⟨hμ.1.1, hμ.1.2, hμ.2⟩, tendsto_const_nhds.congr' ?_, fun N hN => ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact (heq N hN).symm
    · rw [heq N (by omega), sub_self, abs_zero, zero_div]
  obtain ⟨μ₀, hμ₀, -⟩ := existsUnique_dilutedFieldOperator_fixedPoint hθm hθ hSm ν 0 hU2
    (by simp)
  have : IsProbabilityMeasure μ₀ := hμ₀.1.1
  obtain ⟨K₁, hK₁, hcost, m, -, hm⟩ := exists_replicaSymmetricCost_le_and_fixedPoints hθm hSm hθ
    hU hperm h610 h666 0 μ₀ hμ₀.1.2 hμ₀.2
  let K₁' := K₁ * ((q + 1 : ℕ) : ℝ) ^ 3
  have hK₁' : 0 ≤ K₁' := by dsimp [K₁']; positivity
  have hcost' : ∀ (N : ℕ) (γ : ℝ≥0), (γ : ℝ) ≤ γ₀ → q + 2 ≤ N →
      replicaSymmetricCost θ ν γ N (q + 1) ≤ K₁' / N :=
    fun N γ hγ hN => hcost N (q + 1) γ hγ (by omega)
  let K₂ : ℝ := ((q + 1 : ℕ) : ℝ)⁻¹ * ((2 * (q + 1) * (q + 2) *
    max 1 (4 * (q + 1 : ℕ) * (γ₀ : ℝ) * ((q + 1 : ℕ) * (1 + (γ₀ : ℝ)) + 1)) + 2 * K₁') *
    ∫ x, exp (2 * Sθ x) ∂ν)
  have hK₂ : 0 ≤ K₂ := by
    have hE : 0 ≤ ∫ x, exp (2 * Sθ x) ∂ν := integral_nonneg fun _ => (exp_pos _).le
    dsimp [K₂]
    positivity
  refine ⟨γ₀ * K₂, by positivity, fun γ hγ => ?_⟩
  rcases eq_or_lt_of_le γ.2 with hzero | hγpos
  · have hγzero : γ = 0 := NNReal.eq hzero.symm
    subst γ
    have hzero (N : ℕ) (hN : 0 < N) :
        dilutedPressure (Fin N) (q + 1) θ ν (0 : ℝ≥0) = log 2 := by
      simpa [Fintype.card_units_int] using
        dilutedPressure_zero (ι := Fin N) θ ν (by simpa using hN)
    refine ⟨μ₀, ⟨hμ₀.1.1, hμ₀.1.2, hμ₀.2⟩, ?_, ?_⟩
    · rw [dilutedPressureFormula_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      exact (hzero N (by omega)).symm
    · intro N hN
      rw [dilutedPressureFormula_zero, hzero N (by omega), sub_self, abs_zero]
      positivity
  have hγ0 : 0 < γ := hγpos
  have hγ' : (γ : ℝ) ≤ γ₀ := by exact_mod_cast hγ
  let μ := m γ
  have hμ := hm γ hγ0 hγ'
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨P, hP, hPb⟩ := exists_tendsto_dilutedPressure_abs_sub_le hθm hSm hθ hU h610 hcost' m
    (fun t h1 h2 => (hm t h1 h2).1) (fun t h1 h2 => (hm t h1 h2).2.1)
    (fun t h1 h2 => (hm t h1 h2).2.2) hγ'
  obtain ⟨C, hC⟩ := exists_abs_mul_sub_le_sqrt hθm hSm hθ hU hperm h610 hK₁ hcost m
    (fun t h1 h2 => (hm t h1 h2).1) (fun t h1 h2 => (hm t h1 h2).2.1)
    (fun t h1 h2 => (hm t h1 h2).2.2) hq hγ0 hγ'
  set F : ℝ := dilutedPressureFormula θ ν γ μ with hF
  set B : ℝ := |((q + 2 : ℕ) : ℝ) * dilutedPressure (Fin (q + 2)) (q + 1) θ ν γ -
    ((q + 2 : ℕ) : ℝ) * F| with hB
  have hFlim : Tendsto (fun N : ℕ => dilutedPressure (Fin N) (q + 1) θ ν γ) atTop (𝓝 F) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero'
      (Eventually.of_forall fun N => dist_nonneg)
      (g := fun N : ℕ => B / N + 2 * C / √(N : ℝ)) ?_ ?_)
    · filter_upwards [eventually_ge_atTop (q + 2)] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have h := hC N hN
      rw [← mul_sub, abs_mul, abs_of_pos hN0] at h
      have hsq : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
      have heq : B / N + 2 * C / √(N : ℝ) = (B + 2 * C * √N) / N := by
        field_simp
        linear_combination (-2 * C) * Real.mul_self_sqrt hN0.le
      rw [Real.dist_eq, heq, le_div_iff₀ hN0]
      linarith
    · have h1 : Tendsto (fun N : ℕ => B / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat B
      have h2 : Tendsto (fun N : ℕ => 2 * C / √(N : ℝ)) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using h1.add h2
  have hPF : P = F := tendsto_nhds_unique hP hFlim
  refine ⟨μ, hμ, hFlim, fun N hN => ?_⟩
  rw [← hF, ← hPF]
  exact (hPb N hN).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hγ' hK₂) (Nat.cast_nonneg N))

/-- The fixed-rate form of Theorem 6.4.13. -/
theorem exists_tendsto_dilutedPressure_eq_dilutedPressureFormula {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    {γ₀ : ℝ≥0} (h610 : 16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (h666 : 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
      (4 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) ≤ 1 / 2)
    {γ : ℝ≥0} (hγ : γ ≤ γ₀) :
    ∃ μ : Measure ℝ, (IsProbabilityMeasure μ ∧ μ (Set.Icc (-1 : ℝ) 1) = 1 ∧
        dilutedFieldOperator θ ν γ μ = μ) ∧
      Tendsto (fun N : ℕ => dilutedPressure (Fin N) (q + 1) θ ν γ) atTop
        (𝓝 (dilutedPressureFormula θ ν γ μ)) ∧
      ∃ K : ℝ, ∀ N : ℕ, q + 2 ≤ N →
        |dilutedPressure (Fin N) (q + 1) θ ν γ - dilutedPressureFormula θ ν γ μ| ≤ K / N := by
  obtain ⟨K, -, h⟩ :=
    exists_uniform_tendsto_dilutedPressure_eq_dilutedPressureFormula hθm hSm hθ hU hperm h610
      h666
  obtain ⟨μ, hμ, hlim, hb⟩ := h γ hγ
  exact ⟨μ, hμ, hlim, K, hb⟩

end SpinGlasses
