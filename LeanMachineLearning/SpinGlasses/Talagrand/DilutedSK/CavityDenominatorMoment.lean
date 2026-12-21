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
  obtain ⟨K₃, hK₃⟩ := exists_integral_integral_exp_mul_abs_le.{u, v} hw L γ₀ (a := 1) zero_le_one
  obtain ⟨K₁, -, hK₁⟩ := exists_integral_exp_mul_abs_tilted_le.{u, v} hw L (a := 1) zero_le_one
  set cη : ℝ := ∫ x, |x| ∂gaussianReal 0 w with hcη
  refine ⟨cη + max K₃ 0, fun ι _ _ p T _ θ hθm hL hθ0 ν _ lam hlam A i => ?_⟩
  have hθmeas : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hprob : ∀ ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} => gaussianReal 0 w).tilted
        (dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2))) := fun ω₀ =>
    isProbabilityMeasure_tilted_dilutedEnergy hθmeas hθ0 (gaussianReal 0 w)
      (ι := {j // j ∉ A}) _ _
  by_cases hi : i ∈ A
  · have hconst : ∀ ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T),
        ∫ σ, |σ i| ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (ω₀ J).1)
          (fun J => (ω₀ J).2) = cη := fun ω₀ => by
      have := hprob ω₀
      have h := integral_map (μ := cavityLaw p θ (gaussianReal 0 w) A (fun J => (ω₀ J).1)
        (fun J => (ω₀ J).2)) (φ := fun σ : ι → ℝ => σ i) (f := fun x : ℝ => |x|)
        (measurable_pi_apply i).aemeasurable continuous_abs.aestronglyMeasurable
      rw [map_apply_cavityLaw_of_mem _ A _ _ hi] at h
      exact h.symm
    simp only [hconst]
    refine ⟨integrable_const _, ?_⟩
    simp
  · set ι₀ := {j // j ∉ A} with hι₀
    have hlam₀ : (lam : ℝ) * (Fintype.card ι₀ - 1).choose (p - 1) ≤ γ₀ := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ lam.val_nonneg) hlam
      exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le_sub_right (Fintype.card_subtype_le _) 1)
    obtain ⟨hI3, hle3⟩ := hK₃ ι₀ p hθm hL hθ0 ν lam hlam₀ ⟨i, hi⟩
    have hpt : ∀ ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T),
        ∫ σ, |σ i| ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (ω₀ J).1)
          (fun J => (ω₀ J).2) =
        ∫ ρ, |ρ ⟨i, hi⟩| ∂(Measure.pi fun _ : ι₀ => gaussianReal 0 w).tilted
          (dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)) := fun ω₀ => by
      have := hprob ω₀
      have h := integral_map (μ := cavityLaw p θ (gaussianReal 0 w) A (fun J => (ω₀ J).1)
        (fun J => (ω₀ J).2)) (φ := fun σ : ι → ℝ => σ i) (f := fun x : ℝ => |x|)
        (measurable_pi_apply i).aemeasurable continuous_abs.aestronglyMeasurable
      rw [map_apply_cavityLaw_of_notMem _ A _ _ hi,
        integral_map (μ := (Measure.pi fun _ : ι₀ => gaussianReal 0 w).tilted
          (dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)))
          (φ := fun ρ : ι₀ → ℝ => ρ ⟨i, hi⟩) (f := fun x : ℝ => |x|)
          (measurable_pi_apply _).aemeasurable continuous_abs.aestronglyMeasurable] at h
      exact h.symm
    simp only [hpt]
    have hexp := fun ω₀ : {J : Finset ι₀ // J.card = p} → ℕ × (ℕ → T) =>
      (hK₁ ι₀ p hL hθ0 (fun J => (ω₀ J).1) (fun J => (ω₀ J).2) ⟨i, hi⟩).1
    have habs : ∀ ω₀ : {J : Finset ι₀ // J.card = p} → ℕ × (ℕ → T),
        Integrable (fun ρ : ι₀ → ℝ => |ρ ⟨i, hi⟩|)
          ((Measure.pi fun _ : ι₀ => gaussianReal 0 w).tilted
            (dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2))) := fun ω₀ =>
      (hexp ω₀).mono' (continuous_abs.measurable.comp (measurable_pi_apply _)).aestronglyMeasurable
        (ae_of_all _ fun ρ => by
          have := Real.add_one_le_exp |ρ ⟨i, hi⟩|
          rw [Real.norm_eq_abs, abs_abs, one_mul]
          linarith)
    have hle : ∀ ω₀ : {J : Finset ι₀ // J.card = p} → ℕ × (ℕ → T),
        ∫ ρ, |ρ ⟨i, hi⟩| ∂(Measure.pi fun _ : ι₀ => gaussianReal 0 w).tilted
          (dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)) ≤
        ∫ ρ, exp (1 * |ρ ⟨i, hi⟩|) ∂(Measure.pi fun _ : ι₀ => gaussianReal 0 w).tilted
          (dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)) := fun ω₀ =>
      integral_mono (habs ω₀) (hexp ω₀) fun ρ => by
        have := Real.add_one_le_exp |ρ ⟨i, hi⟩|
        simp only [one_mul]
        linarith
    have hmeas : Measurable fun ω₀ : {J : Finset ι₀ // J.card = p} → ℕ × (ℕ → T) =>
        ∫ ρ, |ρ ⟨i, hi⟩| ∂(Measure.pi fun _ : ι₀ => gaussianReal 0 w).tilted
          (dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)) :=
      measurable_integral_tilted_dilutedEnergy p hθm
        (f := fun ρ : ι₀ → ℝ => |ρ ⟨i, hi⟩|)
        (continuous_abs.measurable.comp (measurable_pi_apply _)) _
    have hnn : ∀ ω₀ : {J : Finset ι₀ // J.card = p} → ℕ × (ℕ → T),
        0 ≤ ∫ ρ, |ρ ⟨i, hi⟩| ∂(Measure.pi fun _ : ι₀ => gaussianReal 0 w).tilted
          (dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)) := fun ω₀ =>
      integral_nonneg fun _ => abs_nonneg _
    have hint : Integrable (fun ω₀ : {J : Finset ι₀ // J.card = p} → ℕ × (ℕ → T) =>
        ∫ ρ, |ρ ⟨i, hi⟩| ∂(Measure.pi fun _ : ι₀ => gaussianReal 0 w).tilted
          (dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)))
        (Measure.pi fun _ : {J : Finset ι₀ // J.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) :=
      hI3.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω₀ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω₀)]; exact hle ω₀)
    refine ⟨hint, (integral_mono hint hI3 hle).trans ?_⟩
    have hc : 0 ≤ cη := integral_nonneg fun _ => abs_nonneg _
    exact le_trans hle3 (by linarith [le_max_left K₃ 0])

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
  have hci : ∀ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
      Integrable (fun ω₀ => (L : ℝ) * ∑ i ∈ I.val.val, m i ω₀)
        (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) := fun I =>
    (integrable_finsetSum _ fun i _ => hmi i).const_mul _
  obtain ⟨hint, hval⟩ := integrable_and_integral_sum_pi_sum_range_add ν
    (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) hbm hb lam
    (fun (I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}) ω₀ =>
      (L : ℝ) * ∑ i ∈ I.val.val, m i ω₀) hci
  have hfun : (fun z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} →
        ℕ × (ℕ → T)) × ({J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T)) =>
      cavityEnergyBound p θ L A (fun I => (glueDisorder p A z.2 z.1 I).1)
        (fun I => (glueDisorder p A z.2 z.1 I).2) fun i => m i z.2) =
      fun z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} →
          ℕ × (ℕ → T)) × ({J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T)) =>
        ∑ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
          ∑ k ∈ range (z.1 I).1, (|θ ((z.1 I).2 k) 0| + (L : ℝ) * ∑ i ∈ I.val.val, m i z.2) :=
    funext fun z => cavityEnergyBound_glueDisorder p θ L A z.2 z.1 _
  rw [hfun]
  refine ⟨hint, hval.trans_le ?_⟩
  set M₀ : ℝ := ∫ t, |θ t 0| ∂ν with hM₀
  have hM₀0 : 0 ≤ M₀ := integral_nonneg fun _ => abs_nonneg _
  set X : ℝ := M₀ + L * p * K with hX
  have hX0 : 0 ≤ X := add_nonneg hM₀0 (mul_nonneg (mul_nonneg L.val_nonneg (Nat.cast_nonneg _)) hK)
  have hterm : ∀ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
      (lam : ℝ) * (M₀ + ∫ ω₀, (L : ℝ) * ∑ i ∈ I.val.val, m i ω₀ ∂(Measure.pi fun _ :
        {J : Finset {j // j ∉ A} // J.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) ≤ lam * X := fun I => by
    refine mul_le_mul_of_nonneg_left ?_ lam.val_nonneg
    rw [hX, integral_const_mul, integral_finsetSum _ fun i _ => hmi i]
    have : ∑ i ∈ I.val.val, ∫ ω₀, m i ω₀ ∂(Measure.pi fun _ :
        {J : Finset {j // j ∉ A} // J.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤ p * K := by
      calc _ ≤ ∑ _i ∈ I.val.val, K := Finset.sum_le_sum fun i _ => hmK i
        _ = p * K := by rw [Finset.sum_const, nsmul_eq_mul, I.val.property]
    have h2 := mul_le_mul_of_nonneg_left this L.val_nonneg
    rw [mul_assoc]
    exact add_le_add_right h2 M₀
  have hcard : (Fintype.card {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} : ℝ) ≤
      k * (Fintype.card ι - 1).choose (p - 1) := by
    rw [Fintype.card_subtype]
    have := card_filter_not_disjoint_le p A
    exact_mod_cast this.trans (Nat.mul_le_mul_right _ hA)
  calc _ ≤ ∑ _I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, (lam : ℝ) * X :=
        Finset.sum_le_sum fun I _ => hterm I
    _ = (Fintype.card {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} : ℝ) *
        (lam * X) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (k * (Fintype.card ι - 1).choose (p - 1)) * (lam * X) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg lam.val_nonneg hX0)
    _ = k * ((lam : ℝ) * (Fintype.card ι - 1).choose (p - 1)) * X := by ring
    _ ≤ k * γ * X := by gcongr

end SpinGlasses
