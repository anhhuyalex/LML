/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDenominatorBound
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteExponentialMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDisorderSplit
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundMean

/-!
# The mean of the cavity energy bound (Talagrand, Lemma 6.7.10, model input)

Talagrand's `sup_N E ⟨Av |H|⟩ < ∞` at the end of the proof of Lemma 6.7.10: the average
`⟨Av |H|⟩` of the cavity energy is at most `Y = cavityEnergyBound` at the averages `⟨Av |σ_i|⟩`
of the cavity law, and `E Y ≤ K`, uniformly in the number of sites, from (6.173), (6.178) and
Lemma 6.7.3.

## Main declarations

* `SpinGlasses.exists_integral_integral_abs_apply_cavityLaw_le`: `E ⟨Av |σ_i|⟩ ≤ K`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.7.10.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

universe u v

namespace SpinGlasses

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
    (ν : Measure T) [IsProbabilityMeasure ν] (hbm : Measurable fun t => |θ t 0|)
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
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) hbm hb lam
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

end SpinGlasses
