/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FranzLeoneBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.PoissonCloudLogPartition
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.ParameterDerivative
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreshFactorProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.PoissonCloudFreshTerm
import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry

/-!
# The free energy `p_N(γ)` of the diluted model and its derivative (Talagrand's Lemma 6.4.11)

`dilutedPressure` is `p_N(γ) = N⁻¹ E log ∑_σ exp (-H_N(σ))` of (6.104) for the per-clause model of
`Model.lean` with clause counts `Po(l)`, `l C(N-1, p-1) = γ`. The Poisson cloud of
`ForMathlib/Probability/Gibbs` (sources: the clauses, with means `s / C(N-1,p-1)`) has the iterated
integral of the cloud, regrouped as the pairs `(n_I, (τ_{I,j})_j)`, as `N p_N(s)`, and the
derivative of the cloud in `s` is the sum over the clauses of the expected increment of `log Z` for
a fresh clause. The book writes the increment for the first `p` sites (by symmetry between the
sites); the average over all clauses, which is what the derivative produces, equals it by the
symmetry of the model under permutations of the sites, which needs the exchangeability of `θ` and
is not used here.

## Main declarations

* `SpinGlasses.dilutedPressure`: `p_N(γ)`.
* `SpinGlasses.hasDerivAt_dilutedPressure`: Lemma 6.4.11 in the clause-average form,
  `p_N'(γ) = (1/p) C(N,p)⁻¹ ∑_I E log ⟨exp θ(σ_I)⟩`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4, (6.104), (6.109).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal Nat

namespace SpinGlasses

variable {S T : Type*} [Fintype S] [MeasurableSpace T] {p : ℕ}

/-- **The free energy per site `p_N(γ)` of the diluted model** (6.104):
`N⁻¹ E log ∑_σ exp (-H_N(σ))` for the per-clause disorder `⊗_I (Po(l) ⊗ ν^{⊗ℕ})` with
`l = γ / C(N-1, p-1)`, so that the number of terms through a site is Poisson of mean `γ`. -/
noncomputable def dilutedPressure (ι : Type*) [Fintype ι] [LinearOrder ι] (p : ℕ)
    (θ : T → (Fin p → S) → ℝ) (ν : Measure T) (γ : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∫ ω, log (∑ σ, exp (dilutedEnergy p θ
      (fun I => (ω I).1) (fun I => (ω I).2) σ))
    ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure (γ / ((Fintype.card ι - 1).choose (p - 1) : ℝ)).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ => ν))


section Derivative

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Nonempty S] [MeasurableSpace S]
  [MeasurableSingletonClass S] (θ : T → (Fin p → S) → ℝ)

omit [Nonempty ι] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- **Cloud facts for the clause terms.** The terms `θ(x)(σ ∘ I)` of the clauses are measurable and
their sizes integrable with a common bound, under a first-moment bound `|θ| ≤ B`, `B` integrable. -/
theorem measurable_and_integrable_clause_terms (ν : Measure T) (B : T → ℝ) (hB : Integrable B ν)
    (hθB : ∀ x s, |θ x s| ≤ B x) (hθm : ∀ s, Measurable fun x => θ x s) :
    (∀ (I : {I : Finset ι // I.card = p}) (σ : ι → S),
      Measurable fun x => θ x (σ ∘ I.val.orderEmbOfFin I.property)) ∧
    (∀ (I : {I : Finset ι // I.card = p}) (_j : ℕ),
      Integrable (fun x => ∑ σ : ι → S, |θ x (σ ∘ I.val.orderEmbOfFin I.property)|) ν) ∧
    (∀ (I : {I : Finset ι // I.card = p}) (_j : ℕ),
      ∫ x, ∑ σ : ι → S, |θ x (σ ∘ I.val.orderEmbOfFin I.property)| ∂ν ≤
        Fintype.card (ι → S) * ∫ x, B x ∂ν) := by
  have hB0 : ∀ x, 0 ≤ B x := fun x =>
    (abs_nonneg _).trans (hθB x (Classical.arbitrary (Fin p → S)))
  exact measurable_and_integrable_dilutedCloudTerm (ι := ι) θ (fun _ _ => 0) ν B hB hθB
    (fun x s => by simpa using hB0 x) hθm (fun s => measurable_const) |> fun h =>
      ⟨fun I σ => h.1 (Sum.inl I) σ, fun I j => h.2.1 (Sum.inl I) j, fun I j => h.2.2 (Sum.inl I) j⟩

omit [Nonempty ι] in
/-- **The log-partition function of the diluted model is integrable.** -/
theorem integrable_log_sum_exp_dilutedEnergy (ν : Measure T) [IsProbabilityMeasure ν]
    (B : T → ℝ) (hB : Integrable B ν) (hθB : ∀ x s, |θ x s| ≤ B x)
    (hθm : ∀ s, Measurable fun x => θ x s) (m : ℝ≥0) :
    Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      log (∑ σ, exp (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ)))
      (Measure.pi fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure m).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  obtain ⟨hg, hint, hM⟩ := measurable_and_integrable_clause_terms (ι := ι) θ ν B hB hθB hθm
  obtain ⟨hmeas, hint', hM'⟩ := measurable_and_integrable_marks_cloud_terms
    (fun _ : {I : Finset ι // I.card = p} × ℕ => ν)
    (fun (I : {I : Finset ι // I.card = p}) x (σ : ι → S) => θ x
        (σ ∘ I.val.orderEmbOfFin I.property)) hg
    hint hM
  have hF := integrable_log_sum_exp_cloudEnergy_prod
    (ε := fun (I : {I : Finset ι // I.card = p}) j
      (τ : {I : Finset ι // I.card = p} × ℕ → T) (σ : ι → S) =>
      θ (τ (I, j)) (σ ∘ I.val.orderEmbOfFin I.property)) hmeas
    (Measure.infinitePi fun _ : {I : Finset ι // I.card = p} × ℕ => ν) hint' hM'
    (fun _ => m)
  have hmap := (Measure.measurePreserving_pi_prod_infinitePi_curry
    (I := {I : Finset ι // I.card = p}) (K := ℕ) (poissonMeasure m) ν).map_eq
  have hΨ : Measurable fun (z : ({I : Finset ι // I.card = p} → ℕ) ×
      ({I : Finset ι // I.card = p} × ℕ → T)) (I : {I : Finset ι // I.card = p}) =>
      (z.1 I, fun j : ℕ => z.2 (I, j)) := by fun_prop
  have hGm : Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      log (∑ σ, exp (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ)) :=
    Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp
      (measurable_dilutedEnergy_disorder θ hθm σ))
  rw [← hmap]
  exact (integrable_map_measure (hmap ▸ hGm.aestronglyMeasurable) hΨ.aemeasurable).2 hF

omit [Nonempty ι] in
/-- **The cloud with the clauses as sources has free energy `N p_N`.** The iterated integral of
`log Z` over the count vector and the i.i.d. array of marks, for the clause means `s / C(N-1, p-1)`,
is `N p_N(s)`. -/
theorem integral_integral_cloud_eq_card_mul_dilutedPressure (ν : Measure T)
    [IsProbabilityMeasure ν] (B : T → ℝ) (hB : Integrable B ν) (hθB : ∀ x s, |θ x s| ≤ B x)
    (hθm : ∀ s, Measurable fun x => θ x s) (hp : 0 < p) (hpN : p ≤ Fintype.card ι) (s : ℝ) :
    ∫ n, ∫ τ, log (∑ σ, exp (cloudEnergy
        (fun b j (τ : {I : Finset ι // I.card = p} × ℕ → T) (σ : ι → S) =>
          θ (τ (b, j)) (σ ∘ b.val.orderEmbOfFin b.property)) n τ σ))
      ∂Measure.infinitePi (fun _ : {I : Finset ι // I.card = p} × ℕ => ν)
      ∂Measure.pi (fun a : {I : Finset ι // I.card = p} => poissonMeasure
        ((fun _ => (0 : ℝ)) a +
          s * (fun _ => (((Fintype.card ι - 1).choose (p - 1) : ℝ))⁻¹) a).toNNReal) =
      Fintype.card ι * dilutedPressure ι p θ ν s := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set C : ℝ := ((Fintype.card ι - 1).choose (p - 1) : ℝ) with hC
  rw [dilutedPressure, mul_inv_cancel_left₀ hN, ← hC]
  have hm : ((0 : ℝ) + s * C⁻¹).toNNReal = (s / C).toNNReal := by rw [zero_add, div_eq_mul_inv]
  simp only [hm]
  exact Measure.integral_integral_infinitePi_curry (I := {I : Finset ι // I.card = p})
    (poissonMeasure (s / C).toNNReal) ν _
    (integrable_log_sum_exp_dilutedEnergy θ ν B hB hθB hθm (s / C).toNNReal)

omit [Nonempty ι] in
/-- **The expected increment of `log Z` from a fresh clause on the sites `I`**, in the cloud with
the clauses as sources: at the clause mean `m` it is `E log ⟨exp θ(σ_I)⟩` for the Gibbs average of
the diluted system. -/
private theorem integral_integral_cloud_log_sum_exp_add_sub_eq (ν : Measure T)
    [IsProbabilityMeasure ν] (B : T → ℝ) (hB : Integrable B ν) (hθB : ∀ x s, |θ x s| ≤ B x)
    (hθm : ∀ s, Measurable fun x => θ x s) (m : ℝ≥0) (I : {I : Finset ι // I.card = p}) :
    ∫ n, ∫ τ, ∫ x, (log (∑ σ, exp (cloudEnergy
          (fun b j (τ : {I : Finset ι // I.card = p} × ℕ → T) (σ : ι → S) =>
            θ (τ (b, j)) (σ ∘ b.val.orderEmbOfFin b.property)) n τ σ +
              θ x (σ ∘ I.val.orderEmbOfFin I.property))) -
        log (∑ σ, exp (cloudEnergy
          (fun b j (τ : {I : Finset ι // I.card = p} × ℕ → T) (σ : ι → S) =>
            θ (τ (b, j)) (σ ∘ b.val.orderEmbOfFin b.property)) n τ σ)))
          ∂ν ∂Measure.infinitePi (fun _ : {I : Finset ι // I.card = p} × ℕ => ν)
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} => poissonMeasure m) =
      ∫ ω, ∫ x, log (∑ σ,
          (exp (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ) /
            ∑ σ', exp (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ')) *
          exp (θ x (σ ∘ I.val.orderEmbOfFin I.property))) ∂ν
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure m).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  have hFm := measurable_integral_log_sum_exp_add_sub (ν := ν) _
    (measurable_dilutedEnergy_disorder θ hθm)
    (fun x (σ : ι → S) => θ x (σ ∘ I.val.orderEmbOfFin I.property)) fun σ => hθm _
  have hFint := Integrable.of_bound (μ := Measure.pi fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure m).prod (Measure.infinitePi fun _ : ℕ => ν)) hFm.aestronglyMeasurable
    (∫ x, B x ∂ν) (ae_of_all _ fun ω => abs_integral_log_sum_exp_add_sub_le_of_forall ν B hB
      (fun x (σ : ι → S) => θ x (σ ∘ I.val.orderEmbOfFin I.property)) (fun x σ => hθB _ _) _)
  refine (Measure.integral_integral_infinitePi_curry (I := {I : Finset ι // I.card = p})
    (poissonMeasure m) ν _ hFint).trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
  exact integral_congr_ae (ae_of_all _ fun x => log_sum_exp_add_sub
    (fun σ => dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ)
    fun σ => θ x (σ ∘ I.val.orderEmbOfFin I.property))

/-- **Lemma 6.4.11: the derivative of the free energy.** For `γ > 0` and `p ≤ N`,
`p_N'(γ) = (1/p) C(N, p)⁻¹ ∑_I E log ⟨exp θ(σ_I)⟩`, where `⟨·⟩` is the Gibbs average of the
`N`-spin system with parameter `γ`, `θ(σ_I)` is the fresh clause on the sites `I` and the
expectation is over the disorder and the fresh mark `x ~ ν`. Only the first moment of `sup |θ|`
(`|θ| ≤ B`, `B` integrable) is needed. By the symmetry between the sites each term equals the
book's `E log ⟨exp θ(σ_1, …, σ_p)⟩`; the average over `I` is what the derivative produces. -/
theorem hasDerivAt_dilutedPressure (hp : 0 < p) (hpN : p ≤ Fintype.card ι) (ν : Measure T)
    [IsProbabilityMeasure ν] (B : T → ℝ) (hB : Integrable B ν) (hθB : ∀ x s, |θ x s| ≤ B x)
    (hθm : ∀ s, Measurable fun x => θ x s) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (dilutedPressure ι p θ ν)
      ((p : ℝ)⁻¹ * (Fintype.card {I : Finset ι // I.card = p} : ℝ)⁻¹ *
        ∑ I : {I : Finset ι // I.card = p}, ∫ ω, ∫ x, log (∑ σ,
          (exp (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ) /
            ∑ σ', exp (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ')) *
          exp (θ x (σ ∘ I.val.orderEmbOfFin I.property))) ∂ν
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure (γ / ((Fintype.card ι - 1).choose (p - 1) : ℝ)).toNNReal).prod
            (Measure.infinitePi fun _ : ℕ => ν))) γ := by
  set C : ℝ := ((Fintype.card ι - 1).choose (p - 1) : ℝ) with hC
  have hCpos : 0 < C := by
    have : 0 < (Fintype.card ι - 1).choose (p - 1) := Nat.choose_pos (by omega)
    rw [hC]; exact_mod_cast this
  obtain ⟨hg, hint, hM⟩ := measurable_and_integrable_clause_terms (ι := ι) θ ν B hB hθB hθm
  set g : {I : Finset ι // I.card = p} → T → (ι → S) → ℝ :=
    fun I x σ => θ x (σ ∘ I.val.orderEmbOfFin I.property) with hgdef
  have hder := hasDerivAt_integral_log_sum_exp_cloudEnergy_marks
    (fun _ : {I : Finset ι // I.card = p} × ℕ => ν) g hg hint hM
    (fun _ => (0 : ℝ)) (fun _ => C⁻¹) γ
    (fun _ => by simp only [zero_add]; exact mul_pos hγ (inv_pos.2 hCpos))
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hφ := fun s : ℝ => integral_integral_cloud_eq_card_mul_dilutedPressure (ι := ι) θ ν B hB
    hθB hθm hp hpN s
  have h2 := hder.const_mul ((Fintype.card ι : ℝ)⁻¹)
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · beta_reduce
    rw [hφ s, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  · -- the derivative: each clause contributes its expected increment
    have hcard : (p : ℝ) * (Fintype.card {I : Finset ι // I.card = p} : ℝ) =
        Fintype.card ι * C := by
      rw [Fintype.card_finset_len, hC]
      obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := ⟨Fintype.card ι - 1, by omega⟩
      obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
      have := Nat.add_one_mul_choose_eq n k
      rw [hn, hk]
      simp only [Nat.add_sub_cancel]
      exact_mod_cast (by linarith : (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k)
    have hm : ((0 : ℝ) + γ * C⁻¹).toNNReal = (γ / C).toNNReal := by rw [zero_add, div_eq_mul_inv]
    simp only [hm]
    rw [sum_congr rfl fun I _ => congrArg (C⁻¹ * ·)
      (integral_integral_cloud_log_sum_exp_add_sub_eq θ ν B hB hθB hθm (γ / C).toNNReal I)]
    simp_rw [← mul_sum]
    have : (Fintype.card ι : ℝ)⁻¹ * C⁻¹ =
        (p : ℝ)⁻¹ * (Fintype.card {I : Finset ι // I.card = p} : ℝ)⁻¹ := by
      rw [← mul_inv, ← mul_inv, hcard]
    rw [← mul_assoc, this]

omit [Nonempty ι] in
/-- **`p_N` is continuous on `[0, ∞)` at `0`.** The cloud free energy is the series
`∑_n (Poisson weights) E log Z(n)`, differentiable at the boundary mean `0` in its series form. -/
theorem continuousWithinAt_dilutedPressure_zero (hp : 0 < p) (hpN : p ≤ Fintype.card ι)
    (ν : Measure T) [IsProbabilityMeasure ν] (B : T → ℝ) (hB : Integrable B ν)
    (hθB : ∀ x s, |θ x s| ≤ B x) (hθm : ∀ s, Measurable fun x => θ x s) :
    ContinuousWithinAt (dilutedPressure ι p θ ν) (Set.Ici 0) 0 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set C : ℝ := ((Fintype.card ι - 1).choose (p - 1) : ℝ) with hC
  obtain ⟨hg, hint, hM⟩ := measurable_and_integrable_clause_terms (ι := ι) θ ν B hB hθB hθm
  obtain ⟨hmeas, hint', hM'⟩ := measurable_and_integrable_marks_cloud_terms
    (fun _ : {I : Finset ι // I.card = p} × ℕ => ν)
    (fun (I : {I : Finset ι // I.card = p}) x (σ : ι → S) => θ x
        (σ ∘ I.val.orderEmbOfFin I.property)) hg
    hint hM
  have hder := hasDerivAt_tsum_integral_log_sum_exp_cloudEnergy
    (ε := fun (I : {I : Finset ι // I.card = p}) j
      (τ : {I : Finset ι // I.card = p} × ℕ → T) (σ : ι → S) =>
      θ (τ (I, j)) (σ ∘ I.val.orderEmbOfFin I.property)) hmeas
    (Measure.infinitePi fun _ : {I : Finset ι // I.card = p} × ℕ => ν) hint' hM'
    (fun _ => (0 : ℝ)) (fun _ => C⁻¹) 0 (fun _ => by simp)
  have hc := (continuousAt_const (y := (Fintype.card ι : ℝ)⁻¹)).mul hder.continuousAt
  have key : ∀ s : ℝ, 0 ≤ s → dilutedPressure ι p θ ν s = (Fintype.card ι : ℝ)⁻¹ *
      ∑' n : {I : Finset ι // I.card = p} → ℕ,
        (∏ a : {I : Finset ι // I.card = p}, exp (-((fun _ => (0 : ℝ)) a + s * (fun _ => C⁻¹) a)) *
          ((fun _ => (0 : ℝ)) a + s * (fun _ => C⁻¹) a) ^ n a / (n a)!) •
        ∫ ω, log (∑ σ, exp (cloudEnergy
          (fun (I : {I : Finset ι // I.card = p}) j
            (τ : {I : Finset ι // I.card = p} × ℕ → T) (σ : ι → S) =>
            θ (τ (I, j)) (σ ∘ I.val.orderEmbOfFin I.property)) n ω σ))
          ∂Measure.infinitePi (fun _ : {I : Finset ι // I.card = p} × ℕ => ν) := fun s hs => by
    have hs0 : ∀ _ : {I : Finset ι // I.card = p}, (0 : ℝ) ≤ 0 + s * C⁻¹ := fun _ => by
      have : 0 ≤ C⁻¹ := by positivity
      simp only [zero_add]; exact mul_nonneg hs this
    have h := integral_integral_cloud_eq_card_mul_dilutedPressure (ι := ι) θ ν B hB hθB hθm hp
      hpN s
    rw [integral_pi_poissonMeasure_toNNReal_eq_tsum _ hs0] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  exact hc.continuousWithinAt.congr (fun s hs => key s hs) (key 0 le_rfl)

omit [Nonempty ι] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- **`p_N(0) = log |S|`:** with no clause the partition function is `|S|^N`. -/
theorem dilutedPressure_zero (θ : T → (Fin p → S) → ℝ) (ν : Measure T) [IsProbabilityMeasure ν]
    (hN : 0 < Fintype.card ι) :
    dilutedPressure ι p θ ν 0 = log (Fintype.card S) := by
  have h0 : ∀ᵐ ω ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure ((0 : ℝ) / ((Fintype.card ι - 1).choose (p - 1) : ℝ)).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ => ν)), ∀ I, (ω I).1 = 0 := by
    refine ae_all_iff.2 fun I => ?_
    have hfst : ∀ᵐ x ∂(poissonMeasure
        ((0 : ℝ) / ((Fintype.card ι - 1).choose (p - 1) : ℝ)).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ => ν), x.1 = 0 := by
      have h00 : ∀ᵐ n ∂poissonMeasure
          ((0 : ℝ) / ((Fintype.card ι - 1).choose (p - 1) : ℝ)).toNNReal, n = 0 := by
        simp only [zero_div, Real.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
          ae_dirac_eq]
        rfl
      exact Measure.quasiMeasurePreserving_fst.ae (p := fun n : ℕ => n = 0) h00
    exact (measurePreserving_eval (fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure ((0 : ℝ) / ((Fintype.card ι - 1).choose (p - 1) : ℝ)).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ => ν)) I).quasiMeasurePreserving.ae
      (p := fun x : ℕ × (ℕ → T) => x.1 = 0) hfst
  rw [dilutedPressure, integral_congr_ae (g := fun _ => (Fintype.card ι : ℝ) * log (Fintype.card S))
    (h0.mono fun ω hω => by
      simp only [dilutedEnergy, hω, range_zero, sum_empty, sum_const_zero, exp_zero, sum_const,
        card_univ, Fintype.card_fun, nsmul_eq_mul, mul_one, Nat.cast_pow, Real.log_pow])]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp

omit [Nonempty ι] in
/-- **`p_N` is continuous on `[0, ∞)`.** At `0` by `continuousWithinAt_dilutedPressure_zero`, at
`γ > 0` by differentiability (Lemma 6.4.11). -/
theorem continuousOn_dilutedPressure (hp : 0 < p) (hpN : p ≤ Fintype.card ι) (ν : Measure T)
    [IsProbabilityMeasure ν] (B : T → ℝ) (hB : Integrable B ν) (hθB : ∀ x s, |θ x s| ≤ B x)
    (hθm : ∀ s, Measurable fun x => θ x s) :
    ContinuousOn (dilutedPressure ι p θ ν) (Set.Ici 0) := fun x hx => by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  rcases (Set.mem_Ici.1 hx).eq_or_lt with rfl | hpos
  · exact continuousWithinAt_dilutedPressure_zero θ hp hpN ν B hB hθB hθm
  · exact (hasDerivAt_dilutedPressure θ hp hpN ν B hB hθB hθm hpos).continuousAt.continuousWithinAt

end Derivative

end SpinGlasses
