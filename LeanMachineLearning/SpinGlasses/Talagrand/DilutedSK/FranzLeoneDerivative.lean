/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.PoissonCloudFreshTerm
import LeanMachineLearning.ForMathlib.Combinatorics.ClauseTupleComparison
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.PoissonCloudLogPartition
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp

/-!
# The derivative of the interpolated free energy (Talagrand, Lemma 6.5.4)

The Franz-Leone interpolation (6.122) is a Poisson cloud whose sources are the clauses (the
`p`-subsets `I` of the sites, with terms `θ(x)(σ ∘ I)` for a random function `θ`) and the sites
(with terms `u(x)(σ_i)`). We take independent marks `x ~ ν` for all terms, clause counts of mean
`t l` and site counts of mean `(1 - t) γ`, with `l * C(N-1, p-1) = γ` (so that a given site is in
`γ` clauses on average).

`hasDerivAt_dilutedCloud_abs_sub_le` shows that the derivative of `φ(t) = E log Z` satisfies
`|N⁻¹ φ'(t) - (γ / p) (N^{-p} ∑_u H(u) - p N⁻¹ ∑_i Q(i))| ≤ 2 γ K (p - 1) / N`,
where `H(u) = E ∫ log ⟨exp θ(x)(σ ∘ u)⟩ dν(x)` is the expected log of the Gibbs average of a fresh
clause on the sites `u` (for a tuple `u`, not necessarily injective), `Q(i)` the same for a fresh
site term, and `K = ∫ sup |θ| dν`. This is the statement (6.124), with an explicit error, for any
random function `θ` whose law is invariant under permutations of its arguments (exchangeability).

## Main declarations

* `SpinGlasses.dilutedCloudTerm`: the terms of the sources.
* `SpinGlasses.hasDerivAt_dilutedCloud_abs_sub_le`: the derivative estimate.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.5, Lemma 6.5.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal

namespace SpinGlasses

variable {ι S T : Type*} [Fintype ι] [LinearOrder ι] [Fintype S] [MeasurableSpace T] {p : ℕ}

/-- The terms of the sources of the interpolation: the clause `I` carries `θ(x)(σ ∘ I)`, with `I`
enumerated increasingly, and the site `i` carries `u(x)(σ_i)`. -/
noncomputable def dilutedCloudTerm (θ : T → (Fin p → S) → ℝ) (u : T → S → ℝ) :
    {I : Finset ι // I.card = p} ⊕ ι → T → (ι → S) → ℝ :=
  Sum.elim (fun I x σ => θ x (σ ∘ I.val.orderEmbOfFin I.property)) (fun i x σ => u x (σ i))

section Increment

variable [Nonempty S] (θ : T → (Fin p → S) → ℝ) (ν : Measure T) [IsProbabilityMeasure ν]

omit [Nonempty S] [IsProbabilityMeasure ν] in
/-- **Exchangeability of the fresh clause.** If the law of `θ` is invariant under permuting its
`p` arguments, the expected log Gibbs average of a fresh clause on the sites `u ∘ ρ` is the same as
on the sites `u`, for every energy `E`. -/
theorem integral_log_sum_exp_add_sub_comp_perm (hθm : ∀ s, Measurable fun x => θ x s)
    (hexch : ∀ ρ : Equiv.Perm (Fin p),
      ν.map (fun x s => θ x (s ∘ ρ)) = ν.map (fun x s => θ x s)) (E : (ι → S) → ℝ)
    (u : Fin p → ι) (ρ : Equiv.Perm (Fin p)) :
    ∫ x, (log (∑ σ, exp (E σ + θ x (σ ∘ (u ∘ ρ)))) - log (∑ σ, exp (E σ))) ∂ν =
      ∫ x, (log (∑ σ, exp (E σ + θ x (σ ∘ u))) - log (∑ σ, exp (E σ))) ∂ν := by
  set Ψ : ((Fin p → S) → ℝ) → ℝ := fun φ =>
    log (∑ σ, exp (E σ + φ (σ ∘ u))) - log (∑ σ, exp (E σ)) with hΨ
  have hΨm : Measurable Ψ := by
    refine Measurable.sub ?_ measurable_const
    refine Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ =>
      Real.measurable_exp.comp ?_)
    exact measurable_const.add (measurable_pi_apply (σ ∘ u))
  have hmap : ∀ ρ : Equiv.Perm (Fin p), Measurable fun x s => θ x (s ∘ ρ) := fun ρ =>
    measurable_pi_iff.2 fun s => hθm _
  have h1 := integral_map (μ := ν) (hmap ρ).aemeasurable hΨm.aestronglyMeasurable
  have h2 := integral_map (μ := ν) (measurable_pi_iff.2 hθm).aemeasurable
    hΨm.aestronglyMeasurable
  rw [hexch ρ] at h1
  have e1 : ∀ x, Ψ (fun s => θ x (s ∘ ρ)) =
      log (∑ σ, exp (E σ + θ x (σ ∘ (u ∘ ρ)))) - log (∑ σ, exp (E σ)) := fun x => by
    simp only [hΨ, Function.comp_assoc]
  simp_rw [← e1]
  exact h1.symm.trans h2

omit [IsProbabilityMeasure ν] in
/-- A bound by a fresh term: if `|ψ x σ| ≤ B x` the increment of the log-partition function is at
most `∫ B`. -/
theorem abs_integral_log_sum_exp_add_sub_le_of_forall (B : T → ℝ) (hB : Integrable B ν)
    (ψ : T → (ι → S) → ℝ) (hψ : ∀ x σ, |ψ x σ| ≤ B x) (E : (ι → S) → ℝ) :
    |∫ x, (log (∑ σ, exp (E σ + ψ x σ)) - log (∑ σ, exp (E σ))) ∂ν| ≤ ∫ x, B x ∂ν := by
  have h := norm_integral_le_of_norm_le (μ := ν)
    (f := fun x => log (∑ σ, exp (E σ + ψ x σ)) - log (∑ σ, exp (E σ))) hB
    (ae_of_all _ fun x => ?_)
  · simpa [Real.norm_eq_abs] using h
  rw [Real.norm_eq_abs]
  have := abs_log_sum_exp_sub_le_of_forall E (fun σ => ψ x σ) (fun _ => 0)
    (M := B x) (fun σ => by simpa using hψ x σ)
  simpa [add_comm] using this

omit [IsProbabilityMeasure ν] in
/-- A bound by a fresh clause: the increment of the log-partition function is at most
`sup |θ|`. -/
theorem abs_integral_log_sum_exp_add_sub_le (B : T → ℝ)
    (hB : Integrable B ν) (hθB : ∀ x s, |θ x s| ≤ B x) (E : (ι → S) → ℝ) (u : Fin p → ι) :
    |∫ x, (log (∑ σ, exp (E σ + θ x (σ ∘ u))) - log (∑ σ, exp (E σ))) ∂ν| ≤ ∫ x, B x ∂ν :=
  abs_integral_log_sum_exp_add_sub_le_of_forall ν B hB (fun x σ => θ x (σ ∘ u))
    (fun x _ => hθB x _) E

omit [Nonempty S] [IsProbabilityMeasure ν] in
/-- The expected increment is a measurable function of the energy: if `E τ σ` is measurable in `τ`
and `ψ x σ` in `x`, then
`τ ↦ ∫ (log ∑ exp (E τ σ + ψ x σ) - log ∑ exp (E τ σ)) dν` is measurable. -/
theorem measurable_integral_log_sum_exp_add_sub {Ω : Type*} [MeasurableSpace Ω]
    (E : Ω → (ι → S) → ℝ) (hE : ∀ σ, Measurable fun τ => E τ σ) (ψ : T → (ι → S) → ℝ)
    (hψ : ∀ σ, Measurable fun x => ψ x σ) [SFinite ν] :
    Measurable fun τ => ∫ x, (log (∑ σ, exp (E τ σ + ψ x σ)) - log (∑ σ, exp (E τ σ))) ∂ν := by
  have hm : Measurable fun z : Ω × T =>
      log (∑ σ, exp (E z.1 σ + ψ z.2 σ)) - log (∑ σ, exp (E z.1 σ)) := by
    refine Measurable.sub ?_ ?_
    · exact Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ =>
        Real.measurable_exp.comp (((hE σ).comp measurable_fst).add ((hψ σ).comp measurable_snd)))
    · exact Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ =>
        Real.measurable_exp.comp ((hE σ).comp measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

end Increment

section Main

variable [Nonempty S] [Nonempty ι]

omit [Nonempty ι] [Nonempty S] in
/-- The terms of the sources are measurable and their sizes integrable with a common bound. -/
theorem measurable_and_integrable_dilutedCloudTerm (θ : T → (Fin p → S) → ℝ) (u : T → S → ℝ)
    (ν : Measure T)
    (B : T → ℝ) (hB : Integrable B ν) (hθB : ∀ x s, |θ x s| ≤ B x) (huB : ∀ x s, |u x s| ≤ B x)
    (hθm : ∀ s, Measurable fun x => θ x s) (hum : ∀ s, Measurable fun x => u x s) :
    (∀ (a : {I : Finset ι // I.card = p} ⊕ ι) (σ : ι → S),
      Measurable fun x => dilutedCloudTerm θ u a x σ) ∧
    (∀ (a : {I : Finset ι // I.card = p} ⊕ ι) (_j : ℕ),
      Integrable (fun x => ∑ σ, |dilutedCloudTerm θ u a x σ|) ν) ∧
    (∀ (a : {I : Finset ι // I.card = p} ⊕ ι) (_j : ℕ),
      ∫ x, ∑ σ, |dilutedCloudTerm θ u a x σ| ∂ν ≤
        Fintype.card (ι → S) * ∫ x, B x ∂ν) := by
  have hg : ∀ (a : {I : Finset ι // I.card = p} ⊕ ι) (σ : ι → S),
      Measurable fun x => dilutedCloudTerm θ u a x σ := by
    rintro (I | i) σ
    · exact hθm _
    · exact hum _
  have hgB : ∀ (a : {I : Finset ι // I.card = p} ⊕ ι) (x : T) (σ : ι → S),
      |dilutedCloudTerm θ u a x σ| ≤ B x := by
    rintro (I | i) x σ
    · exact hθB _ _
    · exact huB _ _
  have hsumB : ∀ (a : {I : Finset ι // I.card = p} ⊕ ι) (x : T),
      ∑ σ, |dilutedCloudTerm θ u a x σ| ≤ Fintype.card (ι → S) * B x := fun a x =>
    (sum_le_sum fun σ _ => hgB a x σ).trans (by simp)
  have hsumm : ∀ a : {I : Finset ι // I.card = p} ⊕ ι,
      Measurable fun x => ∑ σ, |dilutedCloudTerm θ u a x σ| := fun a =>
    Finset.measurable_sum _ fun σ _ => continuous_abs.measurable.comp (hg a σ)
  have hint : ∀ (a : {I : Finset ι // I.card = p} ⊕ ι) (j : ℕ),
      Integrable (fun x => ∑ σ, |dilutedCloudTerm θ u a x σ|) ν := fun a j =>
    Integrable.mono' (hB.const_mul (Fintype.card (ι → S) : ℝ))
      (hsumm a).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sum_nonneg fun σ _ => abs_nonneg _)]; exact hsumB a x)
  have hM : ∀ (a : {I : Finset ι // I.card = p} ⊕ ι) (j : ℕ),
      ∫ x, ∑ σ, |dilutedCloudTerm θ u a x σ| ∂ν ≤
        Fintype.card (ι → S) * ∫ x, B x ∂ν := fun a j => by
    rw [← integral_const_mul]
    exact integral_mono (hint a j) (hB.const_mul _) (hsumB a)
  exact ⟨hg, hint, hM⟩

/-- **Lemma 6.5.4 (the derivative of the interpolated free energy).** For `0 < t < 1`, clause
counts `Po(t l)` and site counts `Po((1 - t) γ)` (with `l C(N-1,p-1) = γ`), independent marks
`x ~ ν`, terms `θ(x)(σ ∘ I)` for the clauses and `u(x)(σ_i)` for the sites, with
`|θ|, |u| ≤ B` and `B` integrable, and `θ` exchangeable in law (`ν.map θ` invariant under
permuting the arguments), `φ(s) = E log Z` is differentiable at `t` and `N⁻¹ φ'(t)` differs from
`(γ / p) (N^{-p} ∑_v H(v) - p N⁻¹ ∑_i Q(i))` by at most `2 γ (∫ B) (p - 1) / N`. Here
`H(v) = J (θ(x)(σ ∘ v))` and `Q(i) = J (u(x)(σ_i))`, where `J ψ` is the expected increment of
`log Z` when a fresh term `ψ(x)(σ)` is added; `v` is a tuple of sites, not necessarily
injective. -/
theorem hasDerivAt_dilutedCloud_abs_sub_le (hp : 0 < p) (θ : T → (Fin p → S) → ℝ)
    (u : T → S → ℝ) (ν : Measure T) [IsProbabilityMeasure ν] (B : T → ℝ) (hB : Integrable B ν)
    (hθB : ∀ x s, |θ x s| ≤ B x) (huB : ∀ x s, |u x s| ≤ B x)
    (hθm : ∀ s, Measurable fun x => θ x s) (hum : ∀ s, Measurable fun x => u x s)
    (hexch : ∀ ρ : Equiv.Perm (Fin p),
      ν.map (fun x s => θ x (s ∘ ρ)) = ν.map (fun x s => θ x s))
    {γ l t : ℝ} (hγ : 0 < γ)
    (hl : l * ((Fintype.card ι - 1).choose (p - 1) : ℝ) = γ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ (d : ℝ) (J : (T → (ι → S) → ℝ) → ℝ),
      (∀ ψ, J ψ = ∫ n, ∫ τ, ∫ x, (log (∑ σ, exp (cloudEnergy
          (fun b j (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → T) =>
            dilutedCloudTerm θ u b (τ (b, j))) n τ σ + ψ x σ)) -
          log (∑ σ, exp (cloudEnergy
          (fun b j (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → T) =>
            dilutedCloudTerm θ u b (τ (b, j))) n τ σ))) ∂ν
        ∂Measure.infinitePi (fun _ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ => ν)
        ∂Measure.pi fun a : {I : Finset ι // I.card = p} ⊕ ι => poissonMeasure
          (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a +
            t * Sum.elim (fun _ => l) (fun _ => -γ) a).toNNReal) ∧
      HasDerivAt (fun s : ℝ => ∫ n, ∫ τ, log (∑ σ, exp (cloudEnergy
          (fun b j (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → T) =>
            dilutedCloudTerm θ u b (τ (b, j))) n τ σ))
        ∂Measure.infinitePi (fun _ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ => ν)
        ∂Measure.pi fun a : {I : Finset ι // I.card = p} ⊕ ι => poissonMeasure
          (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a +
            s * Sum.elim (fun _ => l) (fun _ => -γ) a).toNNReal) d t ∧
      |(Fintype.card ι : ℝ)⁻¹ * d - γ / p * (((Fintype.card ι : ℝ) ^ p)⁻¹ *
          ∑ v : Fin p → ι, J (fun x σ => θ x (σ ∘ v)) -
        p * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, J (fun x σ => u x (σ i))))| ≤
        2 * γ * (∫ x, B x ∂ν) * (p - 1) / Fintype.card ι := by
  set ε := fun (b : {I : Finset ι // I.card = p} ⊕ ι) (j : ℕ)
    (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → T) => dilutedCloudTerm θ u b (τ (b, j))
  set P := Measure.infinitePi (fun _ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ => ν)
  set pn := Measure.pi fun a : {I : Finset ι // I.card = p} ⊕ ι => poissonMeasure
    (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a +
      t * Sum.elim (fun _ => l) (fun _ => -γ) a).toNNReal
  let J (ψ : T → (ι → S) → ℝ) : ℝ := ∫ n, ∫ τ, ∫ x, (log (∑ σ, exp (cloudEnergy ε n τ σ +
    ψ x σ)) - log (∑ σ, exp (cloudEnergy ε n τ σ))) ∂ν ∂P ∂pn
  have hCpos : (0 : ℝ) < ((Fintype.card ι - 1).choose (p - 1) : ℝ) := by
    rcases Nat.eq_zero_or_pos ((Fintype.card ι - 1).choose (p - 1)) with h | h
    · rw [h] at hl; simp at hl; linarith
    · exact_mod_cast h
  have ht : ∀ a : {I : Finset ι // I.card = p} ⊕ ι,
      0 < Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a +
        t * Sum.elim (fun _ => l) (fun _ => -γ) a := by
    rintro (I | i) <;> simp <;> nlinarith
  obtain ⟨hg, hint, hM⟩ := measurable_and_integrable_dilutedCloudTerm (ι := ι) θ u ν B hB hθB huB
      hθm hum
  have h := hasDerivAt_integral_log_sum_exp_cloudEnergy_marks (fun _ => ν)
    (dilutedCloudTerm θ u) hg hint hM
    (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ)) (Sum.elim (fun _ => l) (fun _ => -γ)) t ht
  refine ⟨∑ I : {I : Finset ι // I.card = p},
      l * J (fun x σ => θ x (σ ∘ I.val.orderEmbOfFin I.property)) +
    ∑ i, -γ * J (fun x σ => u x (σ i)), J, fun _ => rfl, h.congr_deriv (Fintype.sum_sum_type _), ?_⟩
  have hK : ∀ v : Fin p → ι, |J (fun x σ => θ x (σ ∘ v))| ≤ ∫ x, B x ∂ν := fun v => by
    have h2 : ∀ (n : _) (τ : _), |∫ x, (log (∑ σ, exp (cloudEnergy ε n τ σ + θ x (σ ∘ v))) -
        log (∑ σ, exp (cloudEnergy ε n τ σ))) ∂ν| ≤ ∫ x, B x ∂ν := fun n τ =>
      abs_integral_log_sum_exp_add_sub_le θ ν B hB hθB _ v
    have h1 : ∀ n : _, |∫ τ, ∫ x, (log (∑ σ, exp (cloudEnergy ε n τ σ + θ x (σ ∘ v))) -
        log (∑ σ, exp (cloudEnergy ε n τ σ))) ∂ν ∂P| ≤ ∫ x, B x ∂ν := fun n =>
      abs_integral_le_of_forall_abs_le P (h2 n)
    exact abs_integral_le_of_forall_abs_le pn h1
  have hH : ∀ (ρ : Equiv.Perm (Fin p)) (v : Fin p → ι),
      J (fun x σ => θ x (σ ∘ (v ∘ ρ))) = J (fun x σ => θ x (σ ∘ v)) := fun ρ v => by
    refine integral_congr_ae (ae_of_all _ fun n => integral_congr_ae (ae_of_all _ fun τ => ?_))
    exact integral_log_sum_exp_add_sub_comp_perm θ ν hθm hexch _ v ρ
  have key := Finset.abs_inv_mul_sum_clauses_sub_tuple_average_le hp
    (fun v => J (fun x σ => θ x (σ ∘ v))) hK hH hγ.le hl
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  refine le_of_eq_of_le (congrArg abs ?_) key
  simp only [← mul_sum]
  field_simp
  ring

end Main

end SpinGlasses
