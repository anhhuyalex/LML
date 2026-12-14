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
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem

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

/-- The expectation of `cavityLogMean` over the disorder of all clauses, with the disorder written
as the product over the clauses of the law of `(n_I, (t_{I,j})_j)`. -/
theorem integral_cavityLogMean_eq (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (a : ι) (μ : Measure ℝ)
    (ν : Measure T) (lam : ℝ≥0) :
    ∫ ω, cavityLogMean p θ a μ ω ∂dilutedDisorder ι p ν lam =
      ∫ ω, ∫ y : {j // j ∉ ({a} : Finset ι)} → ℝ, log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ,
        (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * cavityObservable p θ a (fun I => (ω I).1)
          (fun I => (ω I).2) ρ) ∂Measure.pi (fun _ => μ)
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  rw [dilutedDisorder_def]
  rfl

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
  have hbox : ∀ᵐ y ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ), ∀ i, |y i| ≤ 1 :=
    Measure.ae_forall_pi_of_ae (P := fun x : ℝ => |x| ≤ 1) μ
      (Filter.mem_of_superset ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ) fun _ => abs_le.2)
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

/-- **The cavity term against the pressure term of (6.105), rate `1/N`.** Let `lam` be the
rate of the clauses with `lam C(N - 1, q) = γ`. The expectation over the disorder of all clauses
of `E_y log ⟨F⟩_y` (`F = Av_ε ℰ(·, ε)` the cavity observable of the removed site `a`, means
`y_i ~ μ` independent, `μ` carried by `[-1, 1]`) is within `C/(N-1)` of the pressure term
`E log ⟨Av ℰ_r⟩_X` of (6.105): `r ~ Po(γ)` terms with i.i.d. data `(Θ_j, X_j) ~ (ν.map θ) ⊗ μ^q`.
Given the counts `n` of the clauses meeting `a`, the two agree off the rare event `Ω` (disjoint
blocks, slot-law invariance `hperm`); on `Ω` both are at most the total count `R = ∑ n` times
a constant. Size bias adds one occurrence and the overlap count bounds the new collisions. -/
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
        γ * (q * γ + γ ^ 2 + q ^ 2 * γ ^ 2 + q ^ 2 * γ) / (Fintype.card ι - 1 : ℕ) := by
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hSint : Integrable Sθ ν :=
    integrable_of_integrable_exp_mul hSm.aemeasurable (ae_of_all _ hS0) two_pos hE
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
  have hθf : Measurable θ := measurable_pi_iff.2 fun s => hθm.comp measurable_prodMk_right
  set κ : Measure (((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)) :=
    (ν.map θ).prod (Measure.pi fun _ : Fin q => μ) with hκ
  have : IsProbabilityMeasure κ := by rw [hκ]; infer_instance
  set f : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)} → ℕ) → ℝ :=
    fun n => ∫ τ, G₁ (fun I => (n I, fun k => τ (I, k)))
      ∂Measure.infinitePi (fun _ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ => ν) with hf
  set h : ℕ → ℝ := fun m => ∫ z, Real.log (termsCavityAverage (F := Fin m) (fun j => (z j).1)
    fun i => (z i.1).2 i.2) ∂Measure.pi (fun _ : Fin m => κ) with hh
  set R : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)} → ℕ) → ℕ :=
    fun n => ∑ C, n C with hR
  set B : Set ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)} → ℕ) :=
    {n | glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d) (fun I => (n I, d.2)) ∈
      removedSitesBad (q + 1) ({a} : Finset ι)} with hB
  have hgood : ∀ n ∉ B, f n = h (R n) := by
    intro n hn
    have hfib := integral_integral_log_cavity_eq_integral_log_termsCavityAverage q hθf hθ ν
      hSint hperm a d n hn μ hμ
    have hcard : Fintype.card (Σ I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 ({a} : Finset ι)}, Fin (glueDisorder (q + 1) ({a} : Finset ι)
          (fun _ => d) (fun I => (n I, d.2)) I.1).1) = R n := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, hR]
      exact sum_congr rfl fun I _ => by rw [glueDisorder_of_not_disjoint _ _ _ _ I.1 I.2]
    have h1 := integral_log_termsCavityAverage_eq_fin (q := q) (F := Σ I : {I : {I : Finset ι //
        I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)}, Fin (glueDisorder (q + 1)
          ({a} : Finset ι) (fun _ => d) (fun I => (n I, d.2)) I.1).1) κ
    rw [hcard] at h1
    exact hfib.trans h1
  have hev : ∀ x : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ,
      MeasurePreserving (Function.eval x) (Measure.infinitePi fun _ : {I : {I : Finset ι //
        I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ => ν) ν := fun x =>
    measurePreserving_eval_infinitePi _ x
  have hfb : ∀ n, |f n| ≤ R n * ∫ t, Sθ t ∂ν := by
    intro n
    have hdomi : Integrable (fun τ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ → T => ∑ C, ∑ k ∈ range (n C), Sθ (τ (C, k)))
        (Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ => ν) :=
      integrable_finsetSum _ fun C _ => integrable_finsetSum _ fun k _ =>
        (hev (C, k)).integrable_comp_of_integrable hSint
    have hpt : ∀ τ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ → T,
        ‖G₁ (fun I => (n I, fun k => τ (I, k)))‖ ≤ ∑ C, ∑ k ∈ range (n C), Sθ (τ (C, k)) := by
      intro τ
      rw [Real.norm_eq_abs]
      refine (abs_cavityLogMean_le hθ μ hμ _).trans (le_of_eq ?_)
      exact cavityBound_glueDisorder a Sθ _ (fun I => (n I, fun k => τ (I, k)))
    have h1 := norm_integral_le_of_norm_le hdomi (ae_of_all _ hpt)
    have hone : ∀ C k, ∫ τ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ → T, Sθ (τ (C, k))
        ∂(Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ => ν) = ∫ t, Sθ t ∂ν := fun C k => by
      have := integral_map (μ := Measure.infinitePi fun _ : {I : {I : Finset ι //
        I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ => ν)
        (hev (C, k)).measurable.aemeasurable (f := Sθ)
        (by rw [(hev (C, k)).map_eq]; exact hSint.aestronglyMeasurable)
      rw [(hev (C, k)).map_eq] at this
      exact this.symm
    have hint1 : ∀ C : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)},
        ∀ k : ℕ, Integrable (fun τ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ → T => Sθ (τ (C, k)))
          (Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
            ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ => ν) := fun C k =>
      (hev (C, k)).integrable_comp_of_integrable hSint
    have hdomval : ∫ τ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ → T, ∑ C, ∑ k ∈ range (n C), Sθ (τ (C, k))
        ∂(Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ => ν) = R n * ∫ t, Sθ t ∂ν := by
      rw [integral_finsetSum (f := fun C (τ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ → T) => ∑ k ∈ range (n C), Sθ (τ (C, k)))
        _ fun C _ => integrable_finsetSum _ fun k _ => hint1 C k]
      have : ∀ C, ∫ τ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ → T, ∑ k ∈ range (n C), Sθ (τ (C, k))
          ∂(Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
            ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ => ν) = n C * ∫ t, Sθ t ∂ν := fun C => by
        rw [integral_finsetSum (f := fun k (τ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ → T) => Sθ (τ (C, k))) _ fun k _ => hint1 C k]
        simp [hone]
      simp only [this, hR]
      push_cast
      rw [sum_mul]
    rw [Real.norm_eq_abs, hdomval] at h1
    exact h1
  have hSΘm : Measurable fun Θ : (Fin (q + 1) → ℤˣ) → ℝ => ∑ x, |Θ x| :=
    Finset.measurable_sum _ fun x _ => (continuous_abs.measurable.comp (measurable_pi_apply x))
  have hSΘle : ∀ t, ∑ x, |θ t x| ≤ 2 ^ (q + 1) * Sθ t := fun t => by
    refine (sum_le_sum fun x _ => hθ t x).trans (le_of_eq ?_)
    simp [sum_const, card_univ, Fintype.card_fin, Fintype.card_units_int]
  have hSΘint : Integrable (fun Θ : (Fin (q + 1) → ℤˣ) → ℝ => ∑ x, |Θ x|) (ν.map θ) := by
    refine (integrable_map_measure hSΘm.aestronglyMeasurable hθf.aemeasurable).2 ?_
    refine ((hSint.const_mul (2 ^ (q + 1))).mono' (hSΘm.comp hθf).aestronglyMeasurable
      (ae_of_all _ fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun x _ => abs_nonneg _)]
    exact hSΘle t
  have hκS : Integrable (fun z : ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) => ∑ x, |z.1 x|) κ :=
    hSΘint.comp_fst _
  have hκae : ∀ᵐ z ∂κ, ∀ k, |z.2 k| ≤ 1 := by
    have := Measure.ae_forall_pi_of_ae (ι := Fin q) (P := (· ∈ Set.Icc (-1 : ℝ) 1)) μ
      ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ)
    exact (Measure.quasiMeasurePreserving_snd (μ := ν.map θ)
      (ν := Measure.pi fun _ : Fin q => μ)).ae (p := fun y => ∀ k, y k ∈ Set.Icc (-1 : ℝ) 1)
      this |>.mono fun z hz k => abs_le.2 (hz k)
  have hκmean : ∫ z, ∑ x, |z.1 x| ∂κ ≤ 2 ^ (q + 1) * ∫ t, Sθ t ∂ν := by
    have h1 : ∫ z, ∑ x, |z.1 x| ∂κ = ∫ Θ, ∑ x, |Θ x| ∂ν.map θ := by
      rw [hκ, integral_fun_fst (fun Θ : (Fin (q + 1) → ℤˣ) → ℝ => ∑ x, |Θ x|)]; simp
    rw [h1, integral_map hθf.aemeasurable hSΘm.aestronglyMeasurable, ← integral_const_mul]
    exact integral_mono ((hSΘint.comp_aemeasurable hθf.aemeasurable)) (hSint.const_mul _) hSΘle
  have hhb : ∀ m, |h m| ≤ m * (2 ^ (q + 1) * ∫ t, Sθ t ∂ν) := fun m =>
    (abs_integral_log_termsCavityAverage_le m κ hκS hκae).trans
      (mul_le_mul_of_nonneg_left hκmean (Nat.cast_nonneg _))
  have hΛ : ∑ _C : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)},
      lam = γ := by
    rw [sum_const, card_univ, card_clause_not_disjoint_singleton, nsmul_eq_mul]
    exact_mod_cast (mul_comm _ _).trans hlam
  have hN' : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    have : 0 < Fintype.card ι - 1 := by omega
    exact_mod_cast this
  have hbad := measure_removedSites_bad_le (ι := ι) ν (q + 1) ({a} : Finset ι) lam (by omega)
    (by omega)
  have hPB : (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.1 ({a} : Finset ι)} => poissonMeasure lam).real B ≤
      (q * γ + γ ^ 2 + q ^ 2 * γ ^ 2) / ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hN', mul_comm, Measure.real, hB, ← measure_removedSitesBad_eq_counts q
      ({a} : Finset ι) d lam ν, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
    have h1 := ENNReal.toReal_mono (by finiteness) hbad
    refine h1.trans (le_of_eq ?_)
    have hl : (lam : ℝ≥0∞) * (((Fintype.card ι - 1).choose q : ℕ) : ℝ≥0∞) = γ := by
      have : lam * (((Fintype.card ι - 1).choose q : ℕ) : ℝ≥0) = γ := by exact_mod_cast hlam
      exact_mod_cast congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) this
    simp only [Finset.card_singleton, Nat.add_sub_cancel, hl]
    have h2 : ((↑(1 ^ 2 * q : ℕ) * (γ : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞) * (γ : ℝ≥0∞) ^ 2 +
        ↑(1 ^ 2 * q ^ 2 : ℕ) * (γ : ℝ≥0∞) ^ 2) : ℝ≥0∞) =
        ((q * γ + γ ^ 2 + q ^ 2 * γ ^ 2 : ℝ≥0) : ℝ≥0∞) := by push_cast; simp
    rw [h2, ENNReal.coe_toReal]
    push_cast
    ring
  have hc₀ : 0 ≤ ∫ t, Sθ t ∂ν := integral_nonneg hS0
  let C := {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)}
  let neighbors (I : C) : Finset C := {J | ¬ Disjoint (I.1.1 \ {a}) (J.1.1 \ {a})}
  have hBiff (n : C → ℕ) : n ∈ B ↔
      (∃ I : C, 2 ≤ n I) ∨ ∃ I J : C, I ≠ J ∧ n I ≠ 0 ∧ n J ≠ 0 ∧
        J ∈ neighbors I := by
    let ω := glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d) (fun I : C => (n I, d.2))
    have hn (I : C) : (ω I.1).1 = n I := by
      dsimp [ω]
      rw [glueDisorder_of_not_disjoint _ _ _ _ I.1 I.2]
    change ω ∈ removedSitesBad (q + 1) {a} ↔ _
    constructor
    · rintro (⟨I, _, hI⟩ | ⟨I, hI, hIa⟩ | ⟨I, J, hIJ, hI, hJ, hIa, hJa, hshare⟩)
      · have hc := card_le_card (inter_subset_right (s₁ := I.1) (s₂ := ({a} : Finset ι)))
        simp only [card_singleton] at hc
        omega
      · exact Or.inl ⟨⟨I, hIa⟩, by rwa [← hn ⟨I, hIa⟩]⟩
      · exact Or.inr ⟨⟨I, hIa⟩, ⟨J, hJa⟩, fun e => hIJ (congrArg Subtype.val e),
          by rwa [← hn ⟨I, hIa⟩], by rwa [← hn ⟨J, hJa⟩], by simpa [neighbors]⟩
    · rintro (⟨I, hI⟩ | ⟨I, J, hIJ, hI, hJ, hshare⟩)
      · exact Or.inr (Or.inl ⟨I.1, hn I ▸ hI, I.2⟩)
      · exact Or.inr (Or.inr ⟨I.1, J.1, fun e => hIJ (Subtype.ext e),
          hn I ▸ hI, hn J ▸ hJ, I.2, J.2, by simpa [neighbors] using hshare⟩)
  have hadd (I : C) (n : C → ℕ) (hshift : n + Pi.single I 1 ∈ B) :
      n ∈ B ∨ ∃ J ∈ neighbors I, n J ≠ 0 := by
    have hself : I ∈ neighbors I := by
      simp only [neighbors, mem_filter, mem_univ, true_and, disjoint_self]
      intro hempty
      have hs : I.1.1 ⊆ ({a} : Finset ι) := sdiff_eq_empty_iff_subset.1 hempty
      have hc := card_le_card hs
      rw [I.1.2, card_singleton] at hc
      omega
    rcases (hBiff _).1 hshift with ⟨J, hJ⟩ | ⟨J, K, hJK, hJ, hK, hshare⟩
    · by_cases hJI : J = I
      · subst J
        simp only [Pi.add_apply, Pi.single_eq_same] at hJ
        exact Or.inr ⟨I, hself, by omega⟩
      · exact Or.inl ((hBiff _).2 (Or.inl ⟨J, by simpa [Pi.single_eq_of_ne hJI] using hJ⟩))
    · by_cases hJI : J = I
      · subst J
        exact Or.inr ⟨K, hshare, by simpa [Pi.single_eq_of_ne hJK.symm] using hK⟩
      · by_cases hKI : K = I
        · subst K
          exact Or.inr ⟨J, by simpa [neighbors, disjoint_comm] using hshare,
            by simpa [Pi.single_eq_of_ne hJI] using hJ⟩
        · exact Or.inl ((hBiff _).2 (Or.inr ⟨J, K, hJK,
            by simpa [Pi.single_eq_of_ne hJI] using hJ,
            by simpa [Pi.single_eq_of_ne hKI] using hK, hshare⟩))
  have hneighbor (I : C) : (∑ J ∈ neighbors I, (lam : ℝ)) ≤
      q ^ 2 * γ / ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    have hc : (neighbors I).card ≤
        #{J : {I : Finset ι // I.card = q + 1} | ¬ Disjoint J.1 ({a} : Finset ι) ∧
          ¬ Disjoint (I.1.1 \ {a}) (J.1 \ {a})} := by
      refine card_le_card_of_injOn Subtype.val (fun J hJ => ?_) Subtype.val_injective.injOn
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, J.2, by simpa [neighbors] using hJ⟩)
    have hcomb := (Nat.mul_le_mul_left (Fintype.card ι - 1) hc).trans
      (card_mul_card_filter_share_le (q + 1) ({a} : Finset ι) I.2)
    rw [card_singleton, Nat.add_sub_cancel, one_mul] at hcomb
    have hreal : ((Fintype.card ι - 1 : ℕ) : ℝ) * (neighbors I).card ≤
        q * (q * ((Fintype.card ι - 1).choose q : ℕ)) := by exact_mod_cast hcomb
    rw [sum_const, nsmul_eq_mul, le_div_iff₀ hN']
    calc _ = (lam : ℝ) * (((Fintype.card ι - 1 : ℕ) : ℝ) * (neighbors I).card) := by ring
      _ ≤ (lam : ℝ) * (q * (q * ((Fintype.card ι - 1).choose q : ℕ))) :=
        mul_le_mul_of_nonneg_left hreal lam.2
      _ = _ := by rw [← hlam]; ring
  have hweighted := integral_indicator_total_count_le_of_add_single (fun _ : C => lam) B
    neighbors hadd
  have hweighted' := hweighted.trans (sum_le_sum fun I _ =>
    mul_le_mul_of_nonneg_left (add_le_add hPB (hneighbor I)) lam.2)
  rw [← sum_mul] at hweighted'
  have hlamsum : (∑ _ : C, (lam : ℝ)) = γ := by exact_mod_cast hΛ
  rw [hlamsum, ← add_div] at hweighted'
  have key := abs_integral_sub_integral_poissonMeasure_le_mul_indicator (fun _ : C => lam) B f h
    (fun n => (hfb n).trans_eq (mul_comm _ _)) (fun m => (hhb m).trans_eq (mul_comm _ _)) hgood
  rw [hΛ] at key
  rw [hStepA, hStepB]
  refine key.trans ((mul_le_mul_of_nonneg_left hweighted' (by positivity)).trans (le_of_eq ?_))
  ring

end PressureTerm

end SpinGlasses
