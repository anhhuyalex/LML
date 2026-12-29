/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityLogAverageIntegral
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityObservableTerms
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.TermsCavityAverage
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEventSingleSite
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiArraySums
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.RareEventTotalCount
import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDisorderSplit
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEvent

/-!
# The cavity term of (6.114) against the pressure term of (6.105)

The cavity term `E ∫ log ⟨F⟩_y dμ^{⊗}(y)` (with `F = Av_ε ℰ(·, ε)` the cavity observable and
independent means `y_i ~ μ`) depends on the clauses meeting the removed site `a` only. Given their
counts `n` it is `E log ⟨Av ℰ_r⟩_X` of (6.105) for `r = ∑ n` terms with i.i.d. data, as soon as the
blocks of the terms are disjoint (off the rare event `Ω`), and the rare event costs `O(1/N)`:
`E[R 1_Ω] ≤ C / (N - 1)` for the total count `R`
(`SpinGlasses.integral_indicator_removedSitesBad_singleton_le`).

## Main declarations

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

section PressureTerm

variable {q : ℕ} {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ} {a : ι}

/-- The clauses of `q + 1` sites that contain `a`. -/
local notation "𝓒[" q ", " a "]" =>
  {I : {I : Finset _ // I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset _)}

/-- **The cavity term as a mean over the counts and the marks of the clauses containing `a`.** The
data of the other clauses are filled with the default `d`. -/
theorem integral_cavityLogMean_eq_integral_counts (hθm : Measurable (Function.uncurry θ))
    (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hE : Integrable (fun t => exp (2 * Sθ t)) ν) (lam : ℝ≥0) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (d : ℕ × (ℕ → T)) :
    ∫ ω, cavityLogMean (q + 1) θ a μ ω ∂dilutedDisorder ι (q + 1) ν lam =
      ∫ n, ∫ τ, cavityLogMean (q + 1) θ a μ (glueDisorder (q + 1) {a} (fun _ => d)
          fun I => (n I, fun k => τ (I, k)))
        ∂Measure.infinitePi (fun _ : 𝓒[q, a] × ℕ => ν)
        ∂Measure.pi (fun _ : 𝓒[q, a] => poissonMeasure lam) := by
  have hm : Measurable fun ω₁ : 𝓒[q, a] → ℕ × (ℕ → T) =>
      cavityLogMean (q + 1) θ a μ (glueDisorder (q + 1) {a} (fun _ => d) ω₁) :=
    (measurable_cavityLogMean hθm μ).comp (measurable_glueDisorder_const (q + 1) _ d)
  have hi : Integrable (fun ω₁ : 𝓒[q, a] → ℕ × (ℕ → T) =>
      cavityLogMean (q + 1) θ a μ (glueDisorder (q + 1) {a} (fun _ => d) ω₁))
      (Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
    refine (integrable_and_integral_exp_cavity_weight (p := q + 1) (ν := ν) lam a hSm hE).1.mono'
      hm.aestronglyMeasurable (ae_of_all _ fun ω₁ => ?_)
    rw [Real.norm_eq_abs, ← cavityCount_glueDisorder a (fun _ => d) ω₁,
      ← cavityBound_glueDisorder a Sθ (fun _ => d) ω₁]
    exact abs_cavityLogMean_le_exp hθ μ hμ _
  refine Eq.trans ?_ (Measure.integral_integral_infinitePi_curry (poissonMeasure lam) ν _ hi).symm
  rw [dilutedDisorder_def]
  refine integral_eq_integral_of_glueDisorder (q + 1) ({a} : Finset ι) _ _ _
    (fun ω₀ ω₁ => cavityLogMean_congr μ fun I hI => ?_) (measurable_cavityLogMean hθm μ)
  rw [glueDisorder_of_not_disjoint _ _ _ _ I hI, glueDisorder_of_not_disjoint _ _ _ _ I hI]

/-- For fixed counts the cavity term is at most the total count times `E S_θ`. -/
theorem abs_integral_cavityLogMean_glueDisorder_le (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν] (hSint : Integrable Sθ ν) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (d : ℕ × (ℕ → T)) (n : 𝓒[q, a] → ℕ) :
    |∫ τ, cavityLogMean (q + 1) θ a μ (glueDisorder (q + 1) {a} (fun _ => d)
        fun I => (n I, fun k => τ (I, k))) ∂Measure.infinitePi (fun _ : 𝓒[q, a] × ℕ => ν)| ≤
      (∫ t, Sθ t ∂ν) * ((∑ I, n I : ℕ) : ℝ) := by
  obtain ⟨hi, he⟩ := Measure.integrable_and_integral_sum_sum_range_infinitePi ν hSint n
  rw [mul_comm, ← nsmul_eq_mul, ← he, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (ae_of_all _ fun τ => ?_)
  exact (abs_cavityLogMean_le hθ μ hμ _).trans_eq
    (cavityBound_glueDisorder a Sθ (fun _ => d) fun I => (n I, fun k => τ (I, k)))

/-- `E log ⟨Av ℰ_m⟩_X` is at most `m 2^{q + 1} E S_θ` for `m` terms with i.i.d. data. -/
theorem abs_integral_log_termsCavityAverage_map_le (hθm : Measurable θ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hSint : Integrable Sθ ν) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (m : ℕ) :
    |∫ z, Real.log (termsCavityAverage (F := Fin m) (fun j => (z j).1) fun i => (z i.1).2 i.2)
        ∂Measure.pi (fun _ : Fin m => (ν.map θ).prod (Measure.pi fun _ : Fin q => μ))| ≤
      (2 ^ (q + 1) * ∫ t, Sθ t ∂ν) * m := by
  have hm : Measurable fun Θ : (Fin (q + 1) → ℤˣ) → ℝ => ∑ x, |Θ x| := by fun_prop
  have hle (t : T) : ∑ x, |θ t x| ≤ 2 ^ (q + 1) * Sθ t :=
    (sum_le_sum fun x _ => hθ t x).trans_eq (by simp [Fintype.card_units_int])
  have hi' : Integrable (fun t => ∑ x, |θ t x|) ν :=
    (hSint.const_mul (2 ^ (q + 1))).mono' (hm.comp hθm).aestronglyMeasurable (ae_of_all _ fun t =>
      (Real.norm_of_nonneg (sum_nonneg fun x _ => abs_nonneg _)).trans_le (hle t))
  have hi : Integrable (fun Θ : (Fin (q + 1) → ℤˣ) → ℝ => ∑ x, |Θ x|) (ν.map θ) :=
    (integrable_map_measure hm.aestronglyMeasurable hθm.aemeasurable).2 hi'
  have : IsProbabilityMeasure (ν.map θ) :=
    (Measure.isProbabilityMeasure_map_iff hθm.aemeasurable).2 inferInstance
  have hae : ∀ᵐ y ∂Measure.pi fun _ : Fin q => μ, ∀ k, |y k| ≤ 1 :=
    (Measure.ae_forall_pi_of_ae μ ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ)).mono
      fun y hy k => abs_le.2 (hy k)
  refine (abs_integral_log_termsCavityAverage_le m _ (hi.comp_fst _)
    (Measure.quasiMeasurePreserving_snd.ae hae)).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hmean : ∫ z, ∑ x, |z.1 x| ∂(ν.map θ).prod (Measure.pi fun _ : Fin q => μ) =
      ∫ t, ∑ x, |θ t x| ∂ν := by
    rw [integral_fun_fst (fun Θ : (Fin (q + 1) → ℤˣ) → ℝ => ∑ x, |Θ x|), probReal_univ, one_smul]
    exact integral_map hθm.aemeasurable hm.aestronglyMeasurable
  rw [hmean, ← integral_const_mul]
  exact integral_mono hi' (hSint.const_mul _) hle

/-- **Off the rare event the cavity term is the pressure term of (6.105)** with the total number of
terms. -/
theorem integral_cavityLogMean_glueDisorder_eq (hθm : Measurable θ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] (hSint : Integrable Sθ ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (d : ℕ × (ℕ → T))
    (n : 𝓒[q, a] → ℕ) (hn : glueDisorder (q + 1) {a} (fun _ => d) (fun I => (n I, d.2)) ∉
      removedSitesBad (q + 1) {a}) :
    ∫ τ, cavityLogMean (q + 1) θ a μ (glueDisorder (q + 1) {a} (fun _ => d)
        fun I => (n I, fun k => τ (I, k))) ∂Measure.infinitePi (fun _ : 𝓒[q, a] × ℕ => ν) =
      ∫ z, Real.log (termsCavityAverage (F := Fin (∑ I, n I)) (fun j => (z j).1)
          fun i => (z i.1).2 i.2) ∂Measure.pi (fun _ : Fin (∑ I, n I) =>
        (ν.map θ).prod (Measure.pi fun _ : Fin q => μ)) := by
  have : IsProbabilityMeasure (ν.map θ) :=
    (Measure.isProbabilityMeasure_map_iff hθm.aemeasurable).2 inferInstance
  have h := integral_log_termsCavityAverage_eq_fin (q := q) (F := Σ I : 𝓒[q, a],
    Fin (glueDisorder (q + 1) {a} (fun _ => d) (fun I => (n I, d.2)) I.val).1)
    ((ν.map θ).prod (Measure.pi fun _ : Fin q => μ))
  rw [card_terms_glueDisorder] at h
  exact (integral_integral_log_cavity_eq_integral_log_termsCavityAverage q hθm hθ ν
    hSint hperm a d n hn μ hμ).trans h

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
  have hθf : Measurable θ := measurable_pi_iff.2 fun s => hθm.comp measurable_prodMk_right
  have hΛ : ∑ _C : 𝓒[q, a], lam = γ := by
    rw [sum_const, card_univ, card_clause_not_disjoint_singleton, nsmul_eq_mul]
    exact_mod_cast (mul_comm _ _).trans hlam
  have key := abs_integral_sub_integral_poissonMeasure_le_mul_indicator (fun _ : 𝓒[q, a] => lam)
    {n | glueDisorder (q + 1) {a} (fun _ => (0, fun _ => t₀)) (fun I => (n I, fun _ => t₀)) ∈
      removedSitesBad (q + 1) {a}} _ _
    (abs_integral_cavityLogMean_glueDisorder_le (a := a) hθ ν hSint μ hμ (0, fun _ => t₀))
    (abs_integral_log_termsCavityAverage_map_le hθf hθ ν hSint μ hμ)
    (integral_cavityLogMean_glueDisorder_eq (a := a) hθf hθ ν hSint hperm μ hμ (0, fun _ => t₀))
  rw [hΛ, ← integral_cavityLogMean_eq_integral_counts hθm hSm hθ ν hE lam μ hμ] at key
  refine key.trans ((mul_le_mul_of_nonneg_left (integral_indicator_removedSitesBad_singleton_le ν
    hq hN _ hlam hΛ) ?_).trans_eq ?_)
  · have : 0 ≤ ∫ t, Sθ t ∂ν := integral_nonneg hS0
    positivity
  · ring

end PressureTerm

end SpinGlasses
