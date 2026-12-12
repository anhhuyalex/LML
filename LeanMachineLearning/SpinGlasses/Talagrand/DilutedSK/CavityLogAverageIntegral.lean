/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityLogAverageComparison
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDisorderSplit
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundExponentialMoment

/-!
# The cavity term of Lemma 6.4.9 integrated over the clauses meeting the removed site

Integrating the pointwise comparison `abs_integral_log_cavity_sub_le` over the disorder of the
clauses meeting `a` (the weights `e^{2s} (1 + R)^3` have the finite mean of
`integrable_and_integral_exp_count_add_mul_sum_pi_poisson_infinitePi`) compares the cavity term
`E log ⟨Av ℰ⟩_-` of (6.114) with `E ∫ log ⟨F⟩_y dμ_γ^{⊗}(y)`, in terms of the clauses meeting `a`
only.

## Main declarations

* `SpinGlasses.integrable_log_integral_cavityObservable`: integrability of the cavity term.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {ι : Type} [Fintype ι] [LinearOrder ι]

/-- **The cavity term of (6.114) is integrable.** The integrand `log ⟨F⟩_-` is the difference of
the log-partition functions of the two systems and `log 2`. -/
theorem integrable_log_integral_cavityObservable (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (B : T → ℝ) (hB : Integrable B ν)
    (hθB : ∀ x s, |θ x s| ≤ B x) (hθm : ∀ s, Measurable fun x => θ x s) (m : ℝ≥0) (a : ι) :
    Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      log (∫ ρ, cavityObservable p θ a (fun I => (ω I).1) (fun I => (ω I).2) ρ
        ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun J => (ω (restrictClause {a} J)).1)
            (fun J => (ω (restrictClause {a} J)).2))))
      (Measure.pi fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure m).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  have hI1 := integrable_log_sum_exp_dilutedEnergy (ι := ι) (S := ℤˣ) θ ν B hB hθB hθm m
  have hI2 := integrable_log_sum_exp_dilutedEnergy (ι := {j // j ∉ ({a} : Finset ι)}) (S := ℤˣ)
    θ ν B hB hθB hθm m
  have hmp : MeasurePreserving
      (fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T))
        (J : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = p}) => ω (restrictClause {a} J))
      (Measure.pi fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure m).prod (Measure.infinitePi fun _ : ℕ => ν))
      (Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = p} =>
        (poissonMeasure m).prod (Measure.infinitePi fun _ : ℕ => ν)) :=
    measurePreserving_pi_comp_injective _ (restrictClause_injective {a})
  have hI2' : Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ, exp (dilutedEnergy p θ
        (fun J => (ω (restrictClause {a} J)).1) (fun J => (ω (restrictClause {a} J)).2) ρ)))
      (Measure.pi fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure m).prod (Measure.infinitePi fun _ : ℕ => ν)) :=
    (hmp.integrable_comp_of_integrable hI2).congr (ae_of_all _ fun ω => by
      simp only [Function.comp_apply]
      congr!)
  refine ((hI1.sub hI2').sub (integrable_const (log (Fintype.card ℤˣ : ℝ)))).congr
    (ae_of_all _ fun ω => ?_)
  simp only [Pi.sub_apply]
  rw [← log_cavity_sum_eq_log_integral_cavityObservable p θ a ω]
  have h := log_sum_exp_dilutedEnergy_eq_cavity θ (fun I => (ω I).1) (fun I => (ω I).2)
    ({a} : Finset ι)
  rw [card_pi_not_not_mem_singleton] at h
  simp only [Function.comp_def] at h
  linarith

section Measurability

variable {q : ℕ} {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}

/-- The cavity observable is a measurable function of the disorder. -/
theorem measurable_cavityObservable_disorder (hθm : Measurable (Function.uncurry θ)) (a : ι)
    (ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ) :
    Measurable fun ω : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T) =>
      cavityObservable (q + 1) θ a (fun I => (ω I).1) (fun I => (ω I).2) ρ := by
  unfold cavityObservable
  refine Measurable.const_mul (Finset.measurable_sum _ fun ε _ => Real.measurable_exp.comp ?_) _
  set σ₀ : ι → ℤˣ := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
    (· ∉ ({a} : Finset ι))).symm (ρ, ε) with hσ₀
  have hr : Measurable fun ω : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T) =>
      (fun I : {I : Finset ι // I.card = q + 1} => if Disjoint I.1 ({a} : Finset ι) then 0
        else (ω I).1) :=
    measurable_pi_iff.2 fun I => by
      by_cases h : Disjoint I.1 ({a} : Finset ι)
      · simp only [h, ite_true]; exact measurable_const
      · simp only [h, ite_false]; exact measurable_fst.comp (measurable_pi_apply I)
  have ht : Measurable fun ω : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T) =>
      (fun I : {I : Finset ι // I.card = q + 1} => (ω I).2) :=
    measurable_pi_iff.2 fun I => measurable_snd.comp (measurable_pi_apply I)
  have hz : Measurable fun ω : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T) =>
      ((fun I : {I : Finset ι // I.card = q + 1} => if Disjoint I.1 ({a} : Finset ι) then 0
        else (ω I).1), ((fun I : {I : Finset ι // I.card = q + 1} => (ω I).2), σ₀)) :=
    hr.prodMk (ht.prodMk measurable_const)
  have h := (measurable_dilutedEnergy_uncurry (ι := ι) (T := T) (X := ℤˣ) (q + 1) hθm).comp hz
  exact fun u hu => h hu

/-- The logarithm of the average of the cavity observable for independent spins of means `y` is
jointly measurable in the disorder and the means. -/
theorem measurable_log_average_cavityObservable (hθm : Measurable (Function.uncurry θ)) (a : ι) :
    Measurable fun z : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) ×
        ({j // j ∉ ({a} : Finset ι)} → ℝ) =>
      log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ,
        (∏ i, (1 + z.2 i * ((ρ i : ℤ) : ℝ)) / 2) *
          cavityObservable (q + 1) θ a (fun I => (z.1 I).1) (fun I => (z.1 I).2) ρ) := by
  refine Real.measurable_log.comp (Finset.measurable_sum _ fun ρ _ => Measurable.mul ?_ ?_)
  · exact Finset.measurable_prod _ fun i _ => (measurable_const.add
      ((measurable_pi_apply i |>.comp measurable_snd).mul measurable_const)).div_const _
  · exact (measurable_cavityObservable_disorder hθm a ρ).comp measurable_fst

/-- The cavity bound is a measurable function of the disorder. -/
theorem measurable_cavityBound_disorder {Sθ : T → ℝ} (hSm : Measurable Sθ) (p : ℕ) (a : ι) :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      cavityBound p Sθ a (fun I => (ω I).1) (fun I => (ω I).2) := by
  simp only [cavityBound_eq_sum_range]
  refine Finset.measurable_sum _ fun I _ => ?_
  exact (measurable_from_prod_countable_right (f := fun z : ℕ × (ℕ → T) =>
    ∑ k ∈ range z.1, Sθ (z.2 k)) fun n => by
      change Measurable fun y : ℕ → T => ∑ k ∈ range n, Sθ (y k)
      exact Finset.measurable_sum _ fun k _ => hSm.comp (measurable_pi_apply k)).comp
    (measurable_pi_apply I.1)

end Measurability

section Bounds

variable {p : ℕ} {θ : T → (Fin p → ℤˣ) → ℝ} {Sθ : T → ℝ}

omit [MeasurableSpace T] in
/-- For means in `[-1, 1]`, `|log ⟨F⟩_y| ≤ s` for the cavity observable. -/
theorem abs_log_average_cavityObservable_le (hθ : ∀ t x, |θ t x| ≤ Sθ t) (a : ι)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {y : {j // j ∉ ({a} : Finset ι)} → ℝ} (hy : ∀ i, |y i| ≤ 1) :
    |log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ,
        (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * cavityObservable p θ a r t ρ)| ≤
      cavityBound p Sθ a r t := by
  obtain ⟨h1, h2⟩ := sum_prod_mul_mem_Icc hy
    (fun ρ => (exp_neg_cavityBound_le_cavityObservable p hθ a r t ρ).1)
    (fun ρ => (exp_neg_cavityBound_le_cavityObservable p hθ a r t ρ).2)
  rw [abs_le]
  constructor
  · have := Real.log_le_log (exp_pos _) h1
    rw [Real.log_exp] at this; linarith
  · have := Real.log_le_log ((exp_pos _).trans_le h1) h2
    rw [Real.log_exp] at this; exact this

end Bounds

section Glue

variable {p : ℕ} (a : ι)

omit [MeasurableSpace T] in
/-- The number of terms of the glued disorder is the total count of the clauses meeting `a`. -/
theorem cavityCount_glueDisorder (ω₀ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = p} →
    ℕ × (ℕ → T)) (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 ({a} : Finset ι)} →
    ℕ × (ℕ → T)) :
    cavityCount p a (fun I => (glueDisorder p {a} ω₀ ω₁ I).1) = ∑ C, (ω₁ C).1 := by
  unfold cavityCount
  exact sum_congr rfl fun I _ => by
    simp only [glueDisorder_of_not_disjoint p {a} ω₀ ω₁ I.1 I.2]

omit [MeasurableSpace T] in
/-- The bound of the cavity energy of the glued disorder is the sum of `S_θ` over the terms. -/
theorem cavityBound_glueDisorder (Sθ : T → ℝ)
    (ω₀ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = p} → ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 ({a} : Finset ι)} →
      ℕ × (ℕ → T)) :
    cavityBound p Sθ a (fun I => (glueDisorder p {a} ω₀ ω₁ I).1)
        (fun I => (glueDisorder p {a} ω₀ ω₁ I).2) =
      ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k) := by
  rw [cavityBound_eq_sum_range]
  exact sum_congr rfl fun I _ => by
    simp only [glueDisorder_of_not_disjoint p {a} ω₀ ω₁ I.1 I.2]

end Glue

section Weights

variable {p : ℕ} {Sθ : T → ℝ} {ν : Measure T} [IsProbabilityMeasure ν] (lam : ℝ≥0) (a : ι)

/-- **The exponential weight is integrable for the clauses meeting `a`,** with integral
`exp (γ (e E e^{2 S_θ} - 1))`, `γ = lam · #{I ∋ a}`. -/
theorem integrable_and_integral_exp_cavity_weight (hSm : Measurable Sθ)
    (hE : Integrable (fun t => exp (2 * Sθ t)) ν) :
    Integrable (fun ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 ({a} : Finset ι)} →
        ℕ × (ℕ → T) => exp (1 * ((∑ C, (ω₁ C).1 : ℕ) : ℝ) +
          2 * ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k)))
      (Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 ({a} : Finset ι)} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ∧
    ∫ ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 ({a} : Finset ι)} →
        ℕ × (ℕ → T), exp (1 * ((∑ C, (ω₁ C).1 : ℕ) : ℝ) +
          2 * ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k))
      ∂(Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1
        ({a} : Finset ι)} => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) =
      exp (((Fintype.card {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1
          ({a} : Finset ι)} : ℝ≥0) * lam : ℝ≥0) * (exp 1 * ∫ y, exp (2 * Sθ y) ∂ν - 1)) := by
  have h := integrable_and_integral_exp_count_add_mul_sum_pi_poisson_infinitePi (M := {I :
    {I : Finset ι // I.card = p} // ¬ Disjoint I.1 ({a} : Finset ι)}) ν (fun _ => lam) hSm 1 2
    hE
  simpa [sum_const, card_univ, nsmul_eq_mul] using h

/-- The exponential weight of the cavity terms is integrable for the disorder of all clauses. -/
theorem integrable_exp_cavity_weight_disorder (hSm : Measurable Sθ)
    (hE : Integrable (fun t => exp (2 * Sθ t)) ν) :
    Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
        exp (1 * (cavityCount p a (fun I => (ω I).1) : ℝ) +
          2 * cavityBound p Sθ a (fun I => (ω I).1) (fun I => (ω I).2)))
      (Measure.pi fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  set μ : Measure (ℕ × (ℕ → T)) := (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)
    with hμ
  have hΦ := measurePreserving_glueDisorder p {a} μ
  set f : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    exp (1 * (cavityCount p a (fun I => (ω I).1) : ℝ) +
      2 * cavityBound p Sθ a (fun I => (ω I).1) (fun I => (ω I).2)) with hf
  have hfm : Measurable f := by
    refine Real.measurable_exp.comp (Measurable.add (measurable_const.mul ?_)
      (measurable_const.mul (measurable_cavityBound_disorder hSm p a)))
    unfold cavityCount
    exact (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp
      (Finset.measurable_sum _ fun I _ => measurable_fst.comp (measurable_pi_apply I.1))
  have h1 := (integrable_and_integral_exp_cavity_weight lam a hSm hE (p := p)).1
  have h2 : Integrable (f ∘ fun z : ({I : {I : Finset ι // I.card = p} //
      ¬ Disjoint I.1 ({a} : Finset ι)} → ℕ × (ℕ → T)) × ({J : Finset {j // j ∉ ({a} : Finset ι)} //
        J.card = p} → ℕ × (ℕ → T)) => glueDisorder p {a} z.2 z.1)
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1
        ({a} : Finset ι)} => μ).prod (Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} //
          J.card = p} => μ)) := by
    have := h1.comp_fst (Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} //
      J.card = p} => μ)
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [Function.comp_apply, hf]
    rw [cavityCount_glueDisorder a z.2 z.1, cavityBound_glueDisorder a Sθ z.2 z.1]
  rw [← hΦ.map_eq] at *
  exact (integrable_map_measure (hΦ.map_eq ▸ hfm.aestronglyMeasurable)
    hΦ.measurable.aemeasurable).2 h2

end Weights

section Polynomial

/-- **The error of one cavity configuration is dominated by an exponential.** If the union of the
blocks has `k ≤ q R` sites, with `R` the number of terms, and `δ N ≤ γ q`, then the error
`(2 k (k + 1) K₀ + 2 K₁ k³) / N + 8 k δ` of `abs_integral_log_cavity_sub_le` is at most
`6 q³ (4 K₀ + 2 K₁ + 8 γ) e^R / N`, since `R³ ≤ 6 e^R`. -/
theorem cavity_error_le_exp (k R q : ℕ) (hq : 1 ≤ q) (hk : k ≤ q * R) {K₀ K₁ γ δ N : ℝ}
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hγ : 0 ≤ γ) (hN : 0 < N) (hδ0 : 0 ≤ δ) (hδ : δ * N ≤ γ * q) :
    (2 * k * (k + 1) * K₀ + 2 * K₁ * (k : ℝ) ^ 3) / N + 8 * k * δ ≤
      6 * (q : ℝ) ^ 3 * (4 * K₀ + 2 * K₁ + 8 * γ) / N * exp R := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (k : ℝ) ≤ q * R := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hkk : (k : ℝ) * (k + 1) ≤ 2 * (k : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith [mul_nonneg hk0 hk0]
  have hRR : (R : ℝ) ≤ (R : ℝ) ^ 3 := by
    exact_mod_cast Nat.le_self_pow (by norm_num) R
  have hk3 : (k : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 * (R : ℝ) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hk0 hk' 3
  have hR3 : (R : ℝ) ^ 3 ≤ 6 * exp R := by
    have := Real.pow_div_factorial_le_exp (R : ℝ) hR0 3
    norm_num [Nat.factorial] at this
    linarith
  have hq3 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := pow_le_pow_right₀ hq1 (by norm_num)
  have hδq : 8 * (k : ℝ) * (δ * N) ≤ 8 * γ * ((q : ℝ) ^ 3 * (R : ℝ) ^ 3) := by
    calc 8 * (k : ℝ) * (δ * N) ≤ 8 * (q * R : ℝ) * (γ * q) :=
          mul_le_mul (by linarith) hδ (mul_nonneg hδ0 hN.le) (by positivity)
      _ = 8 * γ * ((q : ℝ) ^ 2 * R) := by ring
      _ ≤ 8 * γ * ((q : ℝ) ^ 3 * (R : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hq3 hRR hR0 (by positivity)) (by positivity)
  have hnum : 2 * k * (k + 1) * K₀ + 2 * K₁ * (k : ℝ) ^ 3 + 8 * (k : ℝ) * (δ * N) ≤
      (4 * K₀ + 2 * K₁ + 8 * γ) * ((q : ℝ) ^ 3 * (R : ℝ) ^ 3) := by
    have h1 : 2 * (k : ℝ) * (k + 1) * K₀ ≤ 4 * K₀ * ((q : ℝ) ^ 3 * (R : ℝ) ^ 3) := by
      calc 2 * (k : ℝ) * (k + 1) * K₀ = 2 * K₀ * ((k : ℝ) * (k + 1)) := by ring
        _ ≤ 2 * K₀ * (2 * (k : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hkk (by positivity)
        _ ≤ 2 * K₀ * (2 * ((q : ℝ) ^ 3 * (R : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 4 * K₀ * ((q : ℝ) ^ 3 * (R : ℝ) ^ 3) := by ring
    have h2 : 2 * K₁ * (k : ℝ) ^ 3 ≤ 2 * K₁ * ((q : ℝ) ^ 3 * (R : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hk3 (by positivity)
    nlinarith
  have hfin : (4 * K₀ + 2 * K₁ + 8 * γ) * ((q : ℝ) ^ 3 * (R : ℝ) ^ 3) ≤
      6 * (q : ℝ) ^ 3 * (4 * K₀ + 2 * K₁ + 8 * γ) * exp R := by
    have : (q : ℝ) ^ 3 * (R : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 * (6 * exp R) :=
      mul_le_mul_of_nonneg_left hR3 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * K₀ + 2 * K₁ + 8 * γ by positivity)]
  have hrw : (2 * k * (k + 1) * K₀ + 2 * K₁ * (k : ℝ) ^ 3) / N + 8 * k * δ =
      (2 * k * (k + 1) * K₀ + 2 * K₁ * (k : ℝ) ^ 3 + 8 * (k : ℝ) * (δ * N)) / N := by
    field_simp
  rw [hrw]
  refine (div_le_div_of_nonneg_right (hnum.trans hfin) hN.le).trans (le_of_eq ?_)
  ring

end Polynomial

section Moments

/-- **The moments `S e^{2S}` and `e^{2S}` follow from `S e^{4S}`.** For a nonnegative measurable
`S`, integrability of `S e^{4S}` gives integrability of `S e^{2S}` and of `e^{2S}`, since
`e^x ≤ 1 + x e^x`. -/
theorem integrable_mul_exp_two_and_exp_two {ν : Measure T} [IsProbabilityMeasure ν]
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hS0 : ∀ x, 0 ≤ Sθ x)
    (hU : Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν) :
    Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν ∧
      Integrable (fun t => Real.exp (2 * Sθ t)) ν := by
  have h1 : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν := by
    refine hU.mono' (hSm.mul (Real.measurable_exp.comp (measurable_const.mul hSm))
      ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hS0 x) (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hS0 x])) (hS0 x)
  refine ⟨h1, ?_⟩
  refine ((integrable_const (1 : ℝ)).add (h1.const_mul 2)).mono'
    (Real.measurable_exp.comp (measurable_const.mul hSm)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Pi.add_apply]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2 * Sθ x)))
    (exp_pos (2 * Sθ x)).le
  have h' : Real.exp (2 * Sθ x) * Real.exp (-(2 * Sθ x)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

end Moments

section Main

variable {q : ℕ} {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {ν : Measure T} [IsProbabilityMeasure ν]
  {a : ι} [Nonempty {j // j ∉ ({a} : Finset ι)}]

/-- **(6.115): the cavity term against the cavity pressure of independent means.** Under the
hypotheses of `abs_integral_log_cavity_sub_le` for every choice of the clauses meeting `a`, the
cavity term `E log ⟨Av ℰ⟩_-` of (6.114) is within `C e^{γ (e E e^{2 S_θ} - 1)} / (N - 1)` of
`E ∫ log ⟨F⟩_y dμ^{⊗}(y)`, the same quantity for independent means `y_i ~ μ`, where `γ` is the
rate of the system with `a`, `Λ = γ` the total rate of the clauses meeting `a`,
`|γ - γ_-| (N - 1) ≤ γ q` and `C = 6 q³ (4 K₀ + 2 K₁ + 8 γ)`. -/
theorem abs_integral_cavity_sub_le (hq : 1 ≤ q) (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν)
    {γ γm : ℝ≥0} (h632 : 4 * γ * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    (h632m : 4 * γm * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {γ₀ K₀ K₁ : ℝ} (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hγm : (γm : ℝ) ≤ γ₀)
    (hC : DilutedPropertyC.{0, 0} (q + 1) θ ν (uniformOn (Set.univ : Set ℤˣ))
      (Fintype.card {j // j ∉ ({a} : Finset ι)}) γ₀ K₀ K₀)
    (lam : ℝ≥0) (hlam : (lam : ℝ) * ((Fintype.card {j // j ∉ ({a} : Finset ι)} : ℕ) - 1).choose q =
      γm)
    (hΛ : (Fintype.card {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1
      ({a} : Finset ι)} : ℝ≥0) * lam = γ)
    (hdiff : |(γ : ℝ) - γm| * Fintype.card {j // j ∉ ({a} : Finset ι)} ≤ γ * q)
    (hcost : ∀ k : ℕ, replicaSymmetricCost θ ν γm (Fintype.card {j // j ∉ ({a} : Finset ι)}) k ≤
      K₁ * (k : ℝ) ^ 3 / Fintype.card {j // j ∉ ({a} : Finset ι)})
    {μm μ : Measure ℝ} [IsProbabilityMeasure μm] [IsProbabilityMeasure μ]
    (hμm : μm (Set.Icc (-1 : ℝ) 1) = 1) (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1)
    (hfixm : dilutedFieldOperator θ ν γm μm = μm) (hfix : dilutedFieldOperator θ ν γ μ = μ) :
    |∫ ω, log (∫ ρ, cavityObservable (q + 1) θ a (fun I => (ω I).1) (fun I => (ω I).2) ρ
          ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy (q + 1) θ (fun J => (ω (restrictClause {a} J)).1)
              (fun J => (ω (restrictClause {a} J)).2)))
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) -
      ∫ ω, ∫ y : {j // j ∉ ({a} : Finset ι)} → ℝ, log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ,
          (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) *
            cavityObservable (q + 1) θ a (fun I => (ω I).1) (fun I => (ω I).2) ρ)
          ∂Measure.pi (fun _ : {j // j ∉ ({a} : Finset ι)} => μ)
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))| ≤
      6 * (q : ℝ) ^ 3 * (4 * K₀ + 2 * K₁ + 8 * γ) *
        exp (γ * (exp 1 * ∫ y, exp (2 * Sθ y) ∂ν - 1)) /
        Fintype.card {j // j ∉ ({a} : Finset ι)} := by
  set N' := Fintype.card {j // j ∉ ({a} : Finset ι)} with hN'
  have hN'pos : (0 : ℝ) < N' := Nat.cast_pos.2 Fintype.card_pos
  have hθm' : ∀ s, Measurable fun x => θ x s := fun s => hθm.comp measurable_prodMk_right
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  obtain ⟨hU2, hE⟩ := integrable_mul_exp_two_and_exp_two hSm (fun x => (abs_nonneg _).trans
    (hθ x fun _ => 1)) hU
  have hSint : Integrable Sθ ν := by
    refine hE.mono' hSm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hS0 x)]
    have h1 := Real.add_one_le_exp (2 * Sθ x)
    linarith [hS0 x]
  set μ₀ : Measure (ℕ × (ℕ → T)) := (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)
    with hμ₀
  have hΦ := measurePreserving_glueDisorder (q + 1) ({a} : Finset ι) μ₀
  set G : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    log (∫ ρ, cavityObservable (q + 1) θ a (fun I => (ω I).1) (fun I => (ω I).2) ρ
      ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => uniformOn (Set.univ : Set ℤˣ)).tilted
        (dilutedEnergy (q + 1) θ (fun J => (ω (restrictClause {a} J)).1)
          (fun J => (ω (restrictClause {a} J)).2))) with hGdef
  set Qf : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    ∫ y : {j // j ∉ ({a} : Finset ι)} → ℝ, log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ,
      (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) *
        cavityObservable (q + 1) θ a (fun I => (ω I).1) (fun I => (ω I).2) ρ)
      ∂Measure.pi (fun _ : {j // j ∉ ({a} : Finset ι)} => μ) with hQdef
  have hG : Integrable G (Measure.pi fun _ : {I : Finset ι // I.card = q + 1} => μ₀) :=
    integrable_log_integral_cavityObservable (q + 1) Sθ hSint hθ hθm' lam a
  have hbox : ∀ᵐ y ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ), ∀ i, |y i| ≤ 1 := by
    rw [ae_all_iff]
    intro i
    have : ∀ᵐ x ∂μ, |x| ≤ 1 :=
      (ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)).mono fun x hx => abs_le.2 hx
    exact (measurePreserving_eval (fun _ : {j // j ∉ ({a} : Finset ι)} => μ) i
      ).quasiMeasurePreserving.ae (p := fun x : ℝ => |x| ≤ 1) this
  have hQm : Measurable Qf :=
    ((measurable_log_average_cavityObservable hθm a).stronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ)).measurable
  have hw := integrable_exp_cavity_weight_disorder (p := q + 1) lam a hSm hE (ν := ν)
  have hQ : Integrable Qf (Measure.pi fun _ : {I : Finset ι // I.card = q + 1} => μ₀) := by
    refine hw.mono' hQm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have hs0 : 0 ≤ cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2) :=
      sum_nonneg fun j _ => hS0 _
    have h1 : ‖Qf ω‖ ≤ cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2) := by
      have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ :
        {j // j ∉ ({a} : Finset ι)} => μ) (f := fun y : {j // j ∉ ({a} : Finset ι)} → ℝ =>
        log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ, (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) *
          cavityObservable (q + 1) θ a (fun I => (ω I).1) (fun I => (ω I).2) ρ))
        (C := cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2))
        (hbox.mono fun y hy => by
          rw [Real.norm_eq_abs]
          exact abs_log_average_cavityObservable_le hθ a _ _ hy)
      refine this.trans (le_of_eq ?_)
      simp [Measure.real]
    refine h1.trans ?_
    have hcnt : (0 : ℝ) ≤ (cavityCount (q + 1) a (fun I => (ω I).1) : ℝ) := Nat.cast_nonneg _
    have h2 := Real.add_one_le_exp (cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2))
    refine le_trans (by linarith) (Real.exp_le_exp.2 (show
      cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2) ≤ _ by linarith))
  have : Nonempty T := nonempty_of_isProbabilityMeasure ν
  obtain ⟨hwint, hwval⟩ :=
    integrable_and_integral_exp_cavity_weight (p := q + 1) lam a hSm hE (ν := ν)
  rw [hΛ] at hwval
  set c' : ℝ := 6 * (q : ℝ) ^ 3 * (4 * K₀ + 2 * K₁ + 8 * γ) / N' with hc'
  have hGi := (hΦ.integrable_comp_of_integrable hG).prod_right_ae
  have hfib : ∀ᵐ ω₁ ∂(Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.1 ({a} : Finset ι)} => μ₀),
      |∫ ω₀, (fun ω => G ω - Qf ω) (glueDisorder (q + 1) {a} ω₀ ω₁)
        ∂(Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} =>
          μ₀)| ≤ c' * exp (1 * ((∑ C, (ω₁ C).1 : ℕ) : ℝ) +
            2 * ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k)) := by
    filter_upwards [hGi] with ω₁ hGω₁
    set ω₀' : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ × (ℕ → T) :=
      fun _ => (0, fun _ => Classical.arbitrary T) with hω₀'
    set r : {I : Finset ι // I.card = q + 1} → ℕ := fun I => (glueDisorder (q + 1) {a} ω₀' ω₁ I).1
      with hr
    set t : {I : Finset ι // I.card = q + 1} → ℕ → T :=
      fun I => (glueDisorder (q + 1) {a} ω₀' ω₁ I).2 with ht
    have hFpt : ∀ ω₀, cavityObservable (q + 1) θ a
        (fun I => (glueDisorder (q + 1) {a} ω₀ ω₁ I).1)
        (fun I => (glueDisorder (q + 1) {a} ω₀ ω₁ I).2) = cavityObservable (q + 1) θ a r t :=
      fun ω₀ => cavityObservable_congr_data (q + 1) θ a
        (fun I hI => by simp only [hr, glueDisorder_of_not_disjoint _ _ _ _ I hI])
        (fun I hI k _ => by simp only [ht, glueDisorder_of_not_disjoint _ _ _ _ I hI])
    have hE1 : ∀ ω₀ J, (glueDisorder (q + 1) {a} ω₀ ω₁ (restrictClause {a} J)).1 = (ω₀ J).1 :=
      fun ω₀ J => congrArg Prod.fst (congrFun (glueDisorder_restrictClause (q + 1) {a} ω₀ ω₁) J)
    have hE2 : ∀ ω₀ J, (glueDisorder (q + 1) {a} ω₀ ω₁ (restrictClause {a} J)).2 = (ω₀ J).2 :=
      fun ω₀ J => congrArg Prod.snd (congrFun (glueDisorder_restrictClause (q + 1) {a} ω₀ ω₁) J)
    have hGeq : ∀ ω₀, G (glueDisorder (q + 1) {a} ω₀ ω₁) =
        log (∫ ρ, cavityObservable (q + 1) θ a r t ρ
          ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy (q + 1) θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2))) := by
      intro ω₀
      simp only [hGdef, hE1, hE2, fun ρ => congrFun (hFpt ω₀) ρ]
    have hQeq : ∀ ω₀, Qf (glueDisorder (q + 1) {a} ω₀ ω₁) =
        ∫ y : {j // j ∉ ({a} : Finset ι)} → ℝ, log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ,
          (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * cavityObservable (q + 1) θ a r t ρ)
          ∂Measure.pi (fun _ : {j // j ∉ ({a} : Finset ι)} => μ) := by
      intro ω₀
      simp only [hQdef, fun ρ => congrFun (hFpt ω₀) ρ]
    have hpt := abs_integral_log_cavity_sub_le hθm hSm hθ hU2 h632 h632m hK₀ hγm hC lam hlam
      hcost hμm hμ hfixm hfix r t
    set Q0 : ℝ := ∫ y : {j // j ∉ ({a} : Finset ι)} → ℝ, log (∑ ρ : {j // j ∉ ({a} : Finset ι)} →
      ℤˣ, (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * cavityObservable (q + 1) θ a r t ρ)
      ∂Measure.pi (fun _ : {j // j ∉ ({a} : Finset ι)} => μ) with hQ0
    set A : ({J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ × (ℕ → T)) → ℝ :=
      fun ω₀ => log (∫ ρ, cavityObservable (q + 1) θ a r t ρ
          ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy (q + 1) θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2))) with hA
    have hAint : Integrable A (Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} //
        J.card = q + 1} => μ₀) := hGω₁.congr (ae_of_all _ fun ω₀ => hGeq ω₀)
    have hfeq : ∫ ω₀, (fun ω => G ω - Qf ω) (glueDisorder (q + 1) {a} ω₀ ω₁)
        ∂(Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} =>
          μ₀) = (∫ ω₀, A ω₀ ∂(Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} //
            J.card = q + 1} => μ₀)) - Q0 := by
      have : (fun ω₀ => (fun ω => G ω - Qf ω) (glueDisorder (q + 1) {a} ω₀ ω₁)) =
          fun ω₀ => A ω₀ - Q0 := funext fun ω₀ => by simp only [hGeq, hQeq, hA, hQ0]
      rw [this, integral_sub hAint (integrable_const _), integral_const]
      simp
    rw [hfeq]
    refine hpt.trans ?_
    have hcnt : cavityCount (q + 1) a r = ∑ C, (ω₁ C).1 := cavityCount_glueDisorder a ω₀' ω₁
    have hs : cavityBound (q + 1) Sθ a r t = ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k) :=
      cavityBound_glueDisorder a Sθ ω₀' ω₁
    have hk : (cavityBlocks (q + 1) a r).card ≤ q * ∑ C, (ω₁ C).1 := by
      have := card_cavityBlocks_le (q + 1) a r
      rw [hcnt] at this
      simpa using this
    have hbd := cavity_error_le_exp (cavityBlocks (q + 1) a r).card (∑ C, (ω₁ C).1) q hq hk hK₀
      hK₁ γ.2 hN'pos (abs_nonneg _) hdiff
    rw [hs]
    calc _ ≤ exp (2 * ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k)) *
          (6 * (q : ℝ) ^ 3 * (4 * K₀ + 2 * K₁ + 8 * γ) / N' * exp ((∑ C, (ω₁ C).1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbd (exp_pos _).le
      _ = _ := by rw [hc', Real.exp_add, one_mul]; ring
  have hmain := abs_integral_le_integral_of_abs_integral_fibre_le hΦ (hG.sub hQ)
    (hwint.const_mul c') hfib
  have hsub : ∫ z, (G - Qf) z ∂(Measure.pi fun _ : {I : Finset ι // I.card = q + 1} =>
      μ₀) = (∫ ω, G ω ∂(Measure.pi fun _ : {I : Finset ι // I.card = q + 1} => μ₀)) -
        ∫ ω, Qf ω ∂(Measure.pi fun _ : {I : Finset ι // I.card = q + 1} => μ₀) :=
    integral_sub hG hQ
  rw [hsub, integral_const_mul, hwval] at hmain
  refine hmain.trans (le_of_eq ?_)
  rw [hc']
  ring

end Main

end SpinGlasses
