/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityLogAverageIntegral
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityObservableFibre
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityPressureTermLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEventRemovedSites
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesCountsMixture
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.RareEventTotalCount

/-!
# The cavity term of (6.114) against the pressure term of (6.105)

The cavity term `E ∫ log ⟨F⟩_y dμ^{⊗}(y)` (with `F = Av_ε ℰ(·, ε)` the cavity observable and
independent means `y_i ~ μ`) depends on the clauses meeting the removed site `a` only. Given their
counts `n` it is `E log ⟨Av ℰ_r⟩_X` of (6.105) for `r = ∑ n` terms with i.i.d. data, as soon as the
blocks of the terms are disjoint (off the rare event `Ω`), and the rare event costs
`O(N^{-1/2})`: `E[R 1_Ω] ≤ (t P(Ω) + E R² / t) / 2` for the total count `R`.

## Main declarations

* `SpinGlasses.cavityLogMean`: `E_y log ⟨F⟩_y` for the cavity observable of one disorder.
* `SpinGlasses.abs_integral_cavityLogMean_sub_pressureTerm_le`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.9, (6.105),
  (6.115).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {ι : Type} [Fintype ι] [LinearOrder ι]

/-- **`E_y log ⟨F⟩_y` for the cavity observable of one disorder.** The expectation, over
independent means `y_i ~ μ` of the sites outside `a`, of the logarithm of the average of the
cavity observable `F` of the clauses meeting `a` under the product of the spin laws with means
`y`. -/
noncomputable def cavityLogMean (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (a : ι) (μ : Measure ℝ)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) : ℝ :=
  ∫ y : {j // j ∉ ({a} : Finset ι)} → ℝ, log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ,
    (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * cavityObservable p θ a (fun I => (ω I).1)
      (fun I => (ω I).2) ρ) ∂Measure.pi (fun _ => μ)

section CavityLogMean

variable {q : ℕ} {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ} {a : ι}

/-- `cavityLogMean` is measurable in the disorder. -/
theorem measurable_cavityLogMean (hθm : Measurable (Function.uncurry θ)) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : Measurable (cavityLogMean (q + 1) θ a μ) :=
  ((measurable_log_average_cavityObservable hθm a).stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ)).measurable

omit [MeasurableSpace T] in
/-- `cavityLogMean` only depends on the counts and parameters of the clauses meeting `a`. -/
theorem cavityLogMean_congr (μ : Measure ℝ)
    {ω ω' : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)}
    (h : ∀ I : {I : Finset ι // I.card = q + 1}, ¬ Disjoint I.1 ({a} : Finset ι) →
      ω I = ω' I) : cavityLogMean (q + 1) θ a μ ω = cavityLogMean (q + 1) θ a μ ω' := by
  have := cavityObservable_congr_data (q + 1) θ a (r := fun I => (ω I).1) (r' := fun I => (ω' I).1)
    (t := fun I => (ω I).2) (t' := fun I => (ω' I).2)
    (fun I hI => by rw [h I hI]) (fun I hI k _ => by rw [h I hI])
  simp only [cavityLogMean, this]

omit [MeasurableSpace T] in
/-- **`|E_y log ⟨F⟩_y| ≤ s`** for means carried by `[-1, 1]`. -/
theorem abs_cavityLogMean_le (hθ : ∀ t x, |θ t x| ≤ Sθ t) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1)
    (ω : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) :
    |cavityLogMean (q + 1) θ a μ ω| ≤
      cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2) := by
  have hbox : ∀ᵐ y ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ), ∀ i, |y i| ≤ 1 := by
    rw [ae_all_iff]
    intro i
    have : ∀ᵐ x ∂μ, |x| ≤ 1 :=
      (ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)).mono fun x hx => abs_le.2 hx
    exact (measurePreserving_eval (fun _ : {j // j ∉ ({a} : Finset ι)} => μ) i
      ).quasiMeasurePreserving.ae (p := fun x : ℝ => |x| ≤ 1) this
  have hs0 : 0 ≤ cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2) :=
    sum_nonneg fun j _ => (abs_nonneg _).trans (hθ _ fun _ => 1)
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ :
    {j // j ∉ ({a} : Finset ι)} => μ) (f := fun y : {j // j ∉ ({a} : Finset ι)} → ℝ =>
    log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ, (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) *
      cavityObservable (q + 1) θ a (fun I => (ω I).1) (fun I => (ω I).2) ρ))
    (C := cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2))
    (hbox.mono fun y hy => by
      rw [Real.norm_eq_abs]
      exact abs_log_average_cavityObservable_le hθ a _ _ hy)
  rw [← Real.norm_eq_abs]
  refine this.trans (le_of_eq ?_)
  simp [Measure.real]

end CavityLogMean

section PressureTerm

variable {q : ℕ} {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ} {a : ι}

/-- **The clauses meeting `a` number `C(N - 1, q)`.** -/
theorem card_clauses_meeting_singleton (q : ℕ) (a : ι) :
    Fintype.card {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)} =
      (Fintype.card ι - 1).choose q := by
  have h := card_filter_subset_clause_le (ι := ι) (q + 1) ({a} : Finset ι)
  rw [Fintype.card_subtype]
  have hmap : (univ.filter fun I : {I : Finset ι // I.card = q + 1} =>
      ¬ Disjoint I.1 ({a} : Finset ι)) = univ.filter fun I : {I : Finset ι // I.card = q + 1} =>
      ({a} : Finset ι) ⊆ I.1 := by
    ext I; simp [disjoint_singleton_right]
  rw [hmap, ← card_map (Function.Embedding.subtype _)]
  have hmap2 : (({I : {I : Finset ι // I.card = q + 1} | ({a} : Finset ι) ⊆ I.1} :
      Finset _).map (Function.Embedding.subtype _)) =
      ({x ∈ powersetCard (q + 1) (univ : Finset ι) | ({a} : Finset ι) ⊆ x} : Finset (Finset ι)) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
      mem_powersetCard, subset_univ]
    exact ⟨fun ⟨I, hI, hx⟩ => hx ▸ ⟨I.2, hI⟩, fun ⟨hx, htx⟩ => ⟨⟨x, hx⟩, htx, rfl⟩⟩
  rw [hmap2, card_filter_powersetCard_subset ({a} : Finset ι) univ (q + 1) (subset_univ _)
    (by simp), card_univ, card_singleton]
  simp

omit [MeasurableSpace T] in
/-- **`|E_y log ⟨F⟩_y|` is dominated by the exponential weight `e^{R + 2 s}`** of the clauses
meeting `a`, whose integral is finite (`integrable_exp_cavity_weight_disorder`). -/
theorem abs_cavityLogMean_le_exp (hθ : ∀ t x, |θ t x| ≤ Sθ t) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1)
    (ω : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) :
    |cavityLogMean (q + 1) θ a μ ω| ≤ exp (1 * (cavityCount (q + 1) a (fun I => (ω I).1) : ℝ) +
      2 * cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2)) := by
  refine (abs_cavityLogMean_le hθ μ hμ ω).trans ?_
  have hcnt : (0 : ℝ) ≤ (cavityCount (q + 1) a (fun I => (ω I).1) : ℝ) := Nat.cast_nonneg _
  have hs0 : 0 ≤ cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2) :=
    sum_nonneg fun j _ => (abs_nonneg _).trans (hθ _ fun _ => 1)
  have h2 := Real.add_one_le_exp (cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2))
  exact le_trans (by linarith) (Real.exp_le_exp.2 (show
    cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2) ≤ _ by linarith))

/-- **The cavity term against the pressure term of (6.105), rate `N^{-1/2}`.** Let `lam` be the
rate of the clauses with `lam C(N - 1, q) = γ`. The expectation over the disorder of all clauses
of `E_y log ⟨F⟩_y` (`F = Av_ε ℰ(·, ε)` the cavity observable of the removed site `a`, means
`y_i ~ μ` independent, `μ` carried by `[-1, 1]`) is within `C N^{-1/2}` of the pressure term
`E log ⟨Av ℰ_r⟩_X` of (6.105): `r ~ Po(γ)` terms with i.i.d. data `(Θ_j, X_j) ~ (ν.map θ) ⊗ μ^q`.
Given the counts `n` of the clauses meeting `a`, the two agree off the rare event `Ω` (disjoint
blocks, slot-law invariance `hperm`); on `Ω` both are at most the total count `R = ∑ n` times
a constant, and `E[R 1_Ω] ≤ (t P(Ω) + E R² / t) / 2` with `t = √(N - 1)`. -/
theorem abs_integral_cavityLogMean_sub_pressureTerm_le (hq : 1 ≤ q)
    (hθm : Measurable (Function.uncurry θ)) (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    (hE : Integrable (fun t => exp (2 * Sθ t)) ν) (a : ι) (hN : q + 2 ≤ Fintype.card ι)
    (lam γ : ℝ≥0) (hlam : (lam : ℝ) * ((Fintype.card ι - 1).choose q) = γ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    |∫ ω, cavityLogMean (q + 1) θ a μ ω ∂dilutedDisorder ι (q + 1) ν lam -
        ∫ m, ∫ z, Real.log (termsCavityAverage (F := Fin m) (fun j => (z j).1)
          fun i => (z i.1).2 i.2) ∂Measure.pi (fun _ : Fin m =>
            (ν.map θ).prod (Measure.pi fun _ : Fin q => μ)) ∂poissonMeasure γ| ≤
      (1 + 2 ^ (q + 1)) * (∫ t, Sθ t ∂ν) *
        (q * γ + γ ^ 2 + q ^ 2 * γ ^ 2 + γ + γ ^ 2) / (2 * √((Fintype.card ι - 1 : ℕ) : ℝ)) := by
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hSint : Integrable Sθ ν := by
    refine hE.mono' hSm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hS0 x)]
    have h1 := Real.add_one_le_exp (2 * Sθ x)
    linarith [hS0 x]
  have : Nonempty T := nonempty_of_isProbabilityMeasure ν
  obtain ⟨t₀⟩ := this
  set d : ℕ × (ℕ → T) := (0, fun _ => t₀) with hd
  set μ₀ : Measure (ℕ × (ℕ → T)) := (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)
    with hμ₀
  set G₁ : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)} →
      ℕ × (ℕ → T)) → ℝ := fun ω₁ =>
    cavityLogMean (q + 1) θ a μ (glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d) ω₁) with hG₁
  have hStepA : ∫ ω, cavityLogMean (q + 1) θ a μ ω ∂dilutedDisorder ι (q + 1) ν lam =
      ∫ ω₁, G₁ ω₁ ∂Measure.pi (fun _ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 ({a} : Finset ι)} => μ₀) := by
    rw [dilutedDisorder_def]
    refine integral_eq_integral_of_glueDisorder (q + 1) ({a} : Finset ι) μ₀ _ G₁
      (fun ω₀ ω₁ => cavityLogMean_congr μ fun I hI => ?_) (measurable_cavityLogMean hθm μ)
    rw [glueDisorder_of_not_disjoint _ _ _ _ I hI, glueDisorder_of_not_disjoint _ _ _ _ I hI]
  have hG₁m : Measurable G₁ :=
    (measurable_cavityLogMean hθm μ).comp (measurable_glueDisorder_const (q + 1) _ d)
  have hG₁i : Integrable G₁ (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.1 ({a} : Finset ι)} => μ₀) := by
    refine (integrable_and_integral_exp_cavity_weight (p := q + 1) (ν := ν) lam a hSm hE).1.mono'
      hG₁m.aestronglyMeasurable (ae_of_all _ fun ω₁ => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_cavityLogMean_le_exp hθ μ hμ _).trans (le_of_eq ?_)
    rw [cavityCount_glueDisorder a _ ω₁, cavityBound_glueDisorder a Sθ _ ω₁]
  have hStepB : ∫ ω₁, G₁ ω₁ ∂Measure.pi (fun _ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 ({a} : Finset ι)} => μ₀) =
      ∫ n, ∫ τ, G₁ (fun I => (n I, fun k => τ (I, k)))
        ∂Measure.infinitePi (fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ => ν)
        ∂Measure.pi (fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.1 ({a} : Finset ι)} => poissonMeasure lam) :=
    (Measure.integral_integral_infinitePi_curry (poissonMeasure lam) ν G₁ hG₁i).symm
  sorry

end PressureTerm

end SpinGlasses
