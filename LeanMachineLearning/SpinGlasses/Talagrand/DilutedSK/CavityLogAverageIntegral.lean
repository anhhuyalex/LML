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
  simp only [Pi.sub_apply, Function.comp_apply]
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
      · simp only [h, if_true]; exact measurable_const
      · simp only [h, if_false]; exact measurable_fst.comp (measurable_pi_apply I)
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

/-- The number of terms of the glued disorder is the total count of the clauses meeting `a`. -/
theorem cavityCount_glueDisorder (ω₀ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = p} →
    ℕ × (ℕ → T)) (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 ({a} : Finset ι)} →
    ℕ × (ℕ → T)) :
    cavityCount p a (fun I => (glueDisorder p {a} ω₀ ω₁ I).1) = ∑ C, (ω₁ C).1 := by
  unfold cavityCount
  exact sum_congr rfl fun I _ => by
    simp only [glueDisorder_of_not_disjoint p {a} ω₀ ω₁ I.1 I.2]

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

section Main

variable {q : ℕ} {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {ν : Measure T} [IsProbabilityMeasure ν]
  {a : ι} [Nonempty {j // j ∉ ({a} : Finset ι)}]

/-- **(6.115): the cavity term against the cavity pressure of independent means.** Under the
hypotheses of `abs_integral_log_cavity_sub_le` for every choice of the clauses meeting `a`, the
cavity term `E log ⟨Av ℰ⟩_-` of (6.114) is within `C e^{γ (e E e^{2 S_θ} - 1)} / (N - 1)` of
`E ∫ log ⟨F⟩_y dμ^{⊗}(y)`, the same quantity for independent means `y_i ~ μ`, where `γ` is the
rate of the system with `a`, `Λ = γ` the total rate of the clauses meeting `a`,
`|γ - γ_-| (N - 1) ≤ γ q` and `C = 6 e q³ (2 K₀ + 2 K₁ + 8 γ q)`. -/
theorem abs_integral_cavity_sub_le (hq : 1 ≤ q) (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU2 : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (hE : Integrable (fun t => exp (2 * Sθ t)) ν)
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
      6 * exp 1 * (q : ℝ) ^ 3 * (2 * K₀ + 2 * K₁ + 8 * γ * q) *
        exp (γ * (exp 1 * ∫ y, exp (2 * Sθ y) ∂ν - 1)) /
        Fintype.card {j // j ∉ ({a} : Finset ι)} := by
  set N' := Fintype.card {j // j ∉ ({a} : Finset ι)} with hN'
  have hN'pos : (0 : ℝ) < N' := Nat.cast_pos.2 Fintype.card_pos
  have hθm' : ∀ s, Measurable fun x => θ x s := fun s => hθm.comp measurable_prodMk_right
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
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
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    refine le_trans (by linarith) (Real.exp_le_exp.2 (show
      cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2) ≤ _ by linarith))
  sorry

end Main

end SpinGlasses
