/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityEnergyBound
import LeanMachineLearning.ForMathlib.Probability.Moments.SmallDenominator
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteExponentialMoment
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDisorderSplit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundMean
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEventRemovedSites

/-!
# The cavity denominator is not small (Talagrand, Lemma 6.7.10)

For a fixed realization of the disorder, `⟨Av ℰ⟩ = ∫ exp (-H) dQ` is bounded below by
`exp (-⟨Av |H|⟩)` (Jensen) and `⟨Av |H|⟩` is bounded by the linear bound `Y` of
`cavityEnergyBound`. The first part of the file proves the deterministic inequalities
`exp (-Y) ≤ ⟨Av ℰ⟩` and `|⟨Av f ℰ⟩| ≤ C ⟨Av ℰ⟩` for `|f| ≤ C`.

The second part controls the average of `Y` over the disorder. This is Talagrand's
`sup_N E ⟨Av |H|⟩ < ∞` at the end of the proof of Lemma 6.7.10: the average `⟨Av |H|⟩` of the
cavity energy is at most `Y` at the averages `⟨Av |σ_i|⟩` of the cavity law, and `E Y ≤ K`,
uniformly in the number of sites, from (6.173), (6.178) and Lemma 6.7.3.

## Main declarations

* `SpinGlasses.integrable_abs_apply_cavityLaw`: the cavity law integrates every `|σ i|`.
* `SpinGlasses.exp_neg_cavityEnergyBound_le_integral_exp`: the Jensen lower bound.
* `SpinGlasses.abs_integral_mul_exp_le`: `|⟨Av f ℰ⟩| ≤ C ⟨Av ℰ⟩`.
* `SpinGlasses.exists_integral_integral_abs_apply_cavityLaw_le`: `E ⟨Av |σ_i|⟩ ≤ K`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.7.10.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace SpinGlasses

section FixedDisorder

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace T] {p : ℕ}
  {θ : T → (Fin p → ℝ) → ℝ}

omit [MeasurableSpace T] in
/-- The cavity law integrates every `|σ i|` when `η` integrates `|x|`. -/
theorem integrable_abs_apply_cavityLaw (hθm : ∀ t, Measurable (θ t)) (hθ0 : ∀ t x, θ t x ≤ 0)
    (η : Measure ℝ) [IsProbabilityMeasure η] (hη : Integrable (fun x : ℝ => |x|) η)
    (A : Finset ι) (r₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ)
    (t₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ → T) (i : ι) :
    Integrable (fun σ : ι → ℝ => |σ i|) (cavityLaw p θ η A r₀ t₀) := by
  have := isProbabilityMeasure_tilted_dilutedEnergy hθm hθ0 η (ι := {j // j ∉ A}) r₀ t₀
  refine (integrable_map_measure (μ := cavityLaw p θ η A r₀ t₀) (f := fun σ : ι → ℝ => σ i)
    (g := fun x : ℝ => |x|) continuous_abs.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).1 ?_
  by_cases h : i ∈ A
  · rw [map_apply_cavityLaw_of_mem η A r₀ t₀ h]
    exact hη
  · rw [map_apply_cavityLaw_of_notMem η A r₀ t₀ h]
    refine (integrable_map_measure (f := fun ρ : {j // j ∉ A} → ℝ => ρ ⟨i, h⟩)
      (g := fun x : ℝ => |x|) continuous_abs.aestronglyMeasurable
      (measurable_pi_apply (⟨i, h⟩ : {j // j ∉ A})).aemeasurable).2 ?_
    refine integrable_tilted_of_abs_le_envelope
      (e := dilutedEnergy p θ r₀ t₀) (b := fun ρ : {j // j ∉ A} → ℝ => |ρ ⟨i, h⟩|) (A := 0)
      (measurable_dilutedEnergy p hθm r₀ t₀).aemeasurable
      (continuous_abs.measurable.comp (measurable_pi_apply _)).aestronglyMeasurable ?_
      (ae_of_all _ (dilutedEnergy_nonpos hθ0 r₀ t₀)) (ae_of_all _ fun _ => by simp)
    have hmp := measurePreserving_eval (fun _ : {j // j ∉ A} => η) ⟨i, h⟩
    exact hmp.integrable_comp_of_integrable hη

omit [MeasurableSpace T] in
/-- The linear bound is non negative for non negative weights. -/
theorem cavityEnergyBound_nonneg (L : ℝ≥0) (A : Finset ι)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) : 0 ≤ cavityEnergyBound p θ L A r t m :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (abs_nonneg _) (mul_nonneg L.val_nonneg (Finset.sum_nonneg fun i _ => hm i))

omit [MeasurableSpace T] in
/-- **Jensen's lower bound for the cavity denominator (Lemma 6.7.10).**
`⟨Av ℰ⟩ ≥ exp (-Y)`, where `Y` is the linear bound `∑ (|θ (0)| + L ∑ ⟨|σ_i|⟩)` of the cavity
energy at the averages `⟨Av |σ_i|⟩`. -/
theorem exp_neg_cavityEnergyBound_le_integral_exp (hθm : ∀ t, Measurable (θ t))
    (hθ0 : ∀ t x, θ t x ≤ 0) {L : ℝ≥0}
    (hL : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ L * ∑ j, dist (s j) (s' j))
    (η : Measure ℝ) [IsProbabilityMeasure η] (hη : Integrable (fun x : ℝ => |x|) η)
    (A : Finset ι) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) :
    exp (-cavityEnergyBound p θ L A r t (fun i => ∫ σ, |σ i|
        ∂cavityLaw p θ η A (r ∘ restrictClause A) (t ∘ restrictClause A))) ≤
      ∫ σ, exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t σ)
        ∂cavityLaw p θ η A (r ∘ restrictClause A) (t ∘ restrictClause A) := by
  have := isProbabilityMeasure_cavityLaw hθm hθ0 η A (r ∘ restrictClause A)
    (t ∘ restrictClause A)
  obtain ⟨hBi, hBe⟩ := integral_cavityEnergyBound p θ L A r t
    (μ := cavityLaw p θ η A (r ∘ restrictClause A) (t ∘ restrictClause A))
    (integrable_abs_apply_cavityLaw hθm hθ0 η hη A _ _)
  rw [← hBe]
  refine exp_neg_integral_le_integral_exp hBi ?_ fun σ =>
    (abs_le.1 (abs_dilutedEnergy_cavity_le_cavityEnergyBound p hL A r t σ)).1
  refine Integrable.of_bound (C := 1)
    (measurable_exp.comp (measurable_dilutedEnergy p hθm _ t)).aestronglyMeasurable
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.2 (dilutedEnergy_nonpos hθ0 _ t σ)

/-- **`|⟨Av f ℰ⟩| ≤ C ⟨Av ℰ⟩`** for a function bounded by `C`, since `ℰ = exp (-H) > 0`. -/
theorem abs_integral_mul_exp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E f : Ω → ℝ} (hE : Measurable E) (hE0 : ∀ ω, E ω ≤ 0)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    |∫ ω, f ω * exp (E ω) ∂μ| ≤ C * ∫ ω, exp (E ω) ∂μ := by
  have hi : Integrable (fun ω => exp (E ω)) μ :=
    Integrable.of_bound (C := 1) (measurable_exp.comp hE).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (hE0 ω))
  refine abs_integral_le_const_mul_integral μ hi (ae_of_all _ fun ω => ?_)
  rw [abs_mul, abs_exp]
  exact mul_le_mul_of_nonneg_right (hC ω) (exp_pos _).le

end FixedDisorder

section DisorderMean

universe u v

/-- **The site averages of the cavity law are bounded in the mean.** For the Gaussian spin law
`𝒩(0, w)`, non positive `L`-Lipschitz terms and a rate `lam` with `lam binom (N - 1, p - 1) ≤ γ₀`,
the average `∫ |σ i| dQ` over the cavity law `Q` of the disorder of the smaller system is
integrable in the disorder, with mean at most a constant `K` that depends only on `w`, `L`, `γ₀`
(for `i ∉ A` by Lemma 6.7.3, for `i ∈ A` it is the constant `∫ |x| d𝒩(0, w)`). -/
theorem exists_integral_integral_abs_apply_cavityLaw_le {w : ℝ≥0} (hw : w ≠ 0) (L : ℝ≥0)
    (γ₀ : ℝ) :
    ∃ K : ℝ, ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] (p : ℕ) {T : Type v} [MeasurableSpace T]
      {θ : T → (Fin p → ℝ) → ℝ}, Measurable (Function.uncurry θ) →
      (∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ L * ∑ j, dist (s j) (s' j)) →
      (∀ t s, θ t s ≤ 0) → ∀ (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0),
      (lam : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ₀ → ∀ (A : Finset ι) (i : ι),
      Integrable (fun ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T) =>
          ∫ σ, |σ i| ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (ω₀ J).1)
            (fun J => (ω₀ J).2))
        (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ∧
      ∫ ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T),
          ∫ σ, |σ i| ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (ω₀ J).1)
            (fun J => (ω₀ J).2)
        ∂(Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_integral_abs_apply_le.{u, v} hw L γ₀
  have hc : 0 ≤ ∫ x, |x| ∂gaussianReal 0 w := integral_nonneg fun _ => abs_nonneg _
  refine ⟨∫ x, |x| ∂gaussianReal 0 w + K, fun ι _ _ p T _ θ hθm hL hθ0 ν _ lam hlam A i => ?_⟩
  have (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T)) :
      IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} => gaussianReal 0 w).tilted
        (dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2))) :=
    isProbabilityMeasure_tilted_dilutedEnergy (fun t => hθm.comp measurable_prodMk_left) hθ0 _ _ _
  have hmap {J : Type u} (G : Measure (J → ℝ)) (j : J) :
      ∫ σ, |σ j| ∂G = ∫ x, |x| ∂G.map fun σ => σ j :=
    (integral_map (φ := fun σ : J → ℝ => σ j) (measurable_pi_apply j).aemeasurable
      continuous_abs.aestronglyMeasurable).symm
  by_cases hi : i ∈ A
  · simp only [hmap, map_apply_cavityLaw_of_mem _ A _ _ hi]
    exact ⟨integrable_const _, by simpa using hK0⟩
  · have hlam₀ : (lam : ℝ) * (Fintype.card {j // j ∉ A} - 1).choose (p - 1) ≤ γ₀ := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ lam.val_nonneg) hlam
      exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le_sub_right (Fintype.card_subtype_le _) 1)
    obtain ⟨hI, hle⟩ := hK {j // j ∉ A} p hθm hL hθ0 ν lam hlam₀ ⟨i, hi⟩
    simp only [hmap] at hI hle
    simp only [hmap, map_apply_cavityLaw_of_notMem _ A _ _ hi]
    exact ⟨hI, hle.trans (le_add_of_nonneg_left hc)⟩

/-- **The mean of the linear bound for abstract site weights.** The disorder of all clauses is the
pair `(ω₁, ω₀)` of the data of the clauses meeting `A` and of the smaller system, independent with
the Poisson-marked laws of rate `lam`; the weights `m i` are integrable functions of `ω₀` with
means at most `K` and `A` has at most `k` sites. Then `cavityEnergyBound` at `m` is integrable
with mean at most `k γ (M + L p K)`, `M = ∫ |θ (0)| dν`,
`γ ≥ lam binom (N - 1, p - 1)` (Wald's identity and `|I| = p`). -/
theorem integral_cavityEnergyBound_glueDisorder_le {p : ℕ} {T : Type v} [MeasurableSpace T]
    {θ : T → (Fin p → ℝ) → ℝ} (L : ℝ≥0) {ι : Type u} [Fintype ι] [LinearOrder ι]
    (ν : Measure T) [IsProbabilityMeasure ν]
    (hb : Integrable (fun t => |θ t 0|) ν) (lam : ℝ≥0) {γ : ℝ}
    (hlam : (lam : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ) (A : Finset ι) {k : ℕ}
    (hA : A.card ≤ k)
    (m : ι → ({J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T)) → ℝ) {K : ℝ}
    (hmi : ∀ i, Integrable (m i) (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)))
    (hmK : ∀ i, ∫ ω₀, m i ω₀ ∂(Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤ K) (hK : 0 ≤ K) :
    Integrable (fun z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} →
          ℕ × (ℕ → T)) × ({J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T)) =>
        cavityEnergyBound p θ L A (fun I => (glueDisorder p A z.2 z.1 I).1)
          (fun I => (glueDisorder p A z.2 z.1 I).2) fun i => m i z.2)
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
        (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) ∧
    ∫ z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) ×
          ({J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T)),
        cavityEnergyBound p θ L A (fun I => (glueDisorder p A z.2 z.1 I).1)
          (fun I => (glueDisorder p A z.2 z.1 I).2) (fun i => m i z.2)
      ∂((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
        (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) ≤
      k * γ * (∫ t, |θ t 0| ∂ν + L * p * K) := by
  obtain ⟨hint, hval⟩ := integrable_and_integral_sum_pi_sum_range_add ν
    (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) hb lam
    (fun (I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}) ω₀ =>
      (L : ℝ) * ∑ i ∈ I.val.val, m i ω₀) fun I =>
        (integrable_finsetSum _ fun i _ => hmi i).const_mul _
  simp only [cavityEnergyBound_glueDisorder p θ L A]
  refine ⟨hint, hval.trans_le ?_⟩
  have hM₀ : 0 ≤ ∫ t, |θ t 0| ∂ν := integral_nonneg fun _ => abs_nonneg _
  have hterm (I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}) :
      (lam : ℝ) * (∫ t, |θ t 0| ∂ν + ∫ ω₀, (L : ℝ) * ∑ i ∈ I.val.val, m i ω₀ ∂(Measure.pi fun _ :
        {J : Finset {j // j ∉ A} // J.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) ≤
      lam * (∫ t, |θ t 0| ∂ν + L * p * K) := by
    have h := Finset.sum_le_card_nsmul I.val.val _ K fun i _ => hmK i
    rw [I.val.property, nsmul_eq_mul] at h
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hmi i, mul_assoc]
    gcongr
  have hcard : (Fintype.card {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} : ℝ) ≤
      k * (Fintype.card ι - 1).choose (p - 1) := by
    rw [Fintype.card_subtype]
    exact_mod_cast (card_filter_not_disjoint_le p A).trans (Nat.mul_le_mul_right _ hA)
  calc _ ≤ (Fintype.card {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} : ℝ) *
        (lam * (∫ t, |θ t 0| ∂ν + L * p * K)) := by
        rw [← nsmul_eq_mul, ← Finset.card_univ]
        exact Finset.sum_le_card_nsmul _ _ _ fun I _ => hterm I
    _ ≤ (k * (Fintype.card ι - 1).choose (p - 1)) * (lam * (∫ t, |θ t 0| ∂ν + L * p * K)) := by
        gcongr
    _ = k * ((lam : ℝ) * (Fintype.card ι - 1).choose (p - 1)) *
        (∫ t, |θ t 0| ∂ν + L * p * K) := by ring
    _ ≤ k * γ * (∫ t, |θ t 0| ∂ν + L * p * K) := by gcongr

end DisorderMean

end SpinGlasses
