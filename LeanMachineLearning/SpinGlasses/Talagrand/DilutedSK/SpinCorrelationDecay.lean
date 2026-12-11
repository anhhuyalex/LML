/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TwoReplicaCovariance
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureStateTheorem

/-!
# The diluted SK model: spin correlations vanish (the corollary (6.7))

Talagrand derives the pure-state estimate `E |⟨σ₁σ₂⟩ - ⟨σ₁⟩⟨σ₂⟩| ≤ K / N` (6.7) from Property `C`
by taking `n = 2` replicas, `f = 1` and `f' = σ₁¹ (σ₂¹ - σ₂²)`. Here `⟨σ₁σ₂⟩ - ⟨σ₁⟩⟨σ₂⟩` is the
covariance of the two spins under the Gibbs measure of the disorder `ω`, which is
`(Measure.pi fun _ => η).tilted (dilutedEnergy p θ r t)`.

## Main declarations

* `SpinGlasses.DilutedPropertyC.integral_abs_covariance_le`: Property `C(N, γ₀, B, B*)` gives
  `E |cov(s σ_{i₁}, s σ_{i₂})| ≤ 2 (2 B + B*) / N` for two distinct sites and a bounded observable
  `s` of one spin (`s` = the identity on Ising spins). The factor `2` is the constant `Q = 2` in
  `|f'| ≤ Q f`, which the book omits in its display.
* `SpinGlasses.exists_integral_abs_covariance_le`: the unconditional version `E |cov| ≤ K / N`
  under the high-temperature condition (6.10), with `B = 4 p γ₀` and `B* = K₀`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.2, (6.7)–(6.9).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u w₁ w₂

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

/-- **The corollary (6.7) of Property `C`.** If `C(N, γ₀, B, B*)` holds, then for two distinct
sites `i₁ ≠ i₂` of a system of `N` sites with rate `γ ≤ γ₀` and a measurable observable `s` of one
spin with `|s| ≤ 1`,
`E |cov(s σ_{i₁}, s σ_{i₂})| ≤ 2 (2 B + B*) / N`,
where the covariance `⟨s σ_{i₁} s σ_{i₂}⟩ - ⟨s σ_{i₁}⟩⟨s σ_{i₂}⟩` is taken under the Gibbs measure
of the disorder. The proof is the book's: `n = 2`, `f = 1`,
`f' = s(σ_{i₁}¹)(s(σ_{i₂}¹) - s(σ_{i₂}²))` satisfies `f' ∘ T_{i₂} = -f'` and `|f'| ≤ 2 f`,
so (6.9) holds with `k = 2` and `Q = 2`. -/
theorem DilutedPropertyC.integral_abs_covariance_le {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} {η : Measure X} [SigmaFinite η] {N : ℕ} {γ₀ B B' : ℝ}
    (h : DilutedPropertyC.{u, 0} p θ ν η N γ₀ B B') {ι : Type u} [Fintype ι] [LinearOrder ι]
    (hN : Fintype.card ι = N) (lam : ℝ≥0) (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀)
    {i₁ i₂ : ι} (hi : i₁ ≠ i₂) {s : X → ℝ} (hs : Measurable s) (hs1 : ∀ x, |s x| ≤ 1) :
    ∫ ω, |cov[fun x : ι → X => s (x i₁), fun x : ι → X => s (x i₂);
        (Measure.pi fun _ : ι => η).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))]|
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      2 * (2 * B + B') / N := by
  have hs0 : Measurable fun x : Fin 2 → ι → X => x 0 := measurable_pi_apply 0
  have hm : ∀ i : ι, Measurable fun σ : ι → Fin 2 → X => s (σ i 0) := fun i =>
    hs.comp ((measurable_pi_apply 0).comp (measurable_pi_apply i))
  have hm' : ∀ i : ι, Measurable fun σ : ι → Fin 2 → X => s (σ i 1) := fun i =>
    hs.comp ((measurable_pi_apply 1).comp (measurable_pi_apply i))
  have key := h ι hN (Fin 2) lam hlam {i₁, i₂} i₂ 0 1 (f := fun _ => 1)
    (f' := fun σ => s (σ i₁ 0) * (s (σ i₂ 0) - s (σ i₂ 1))) (Q := 2) zero_le_two
    measurable_const ⟨1, fun _ => le_rfl⟩ (fun _ => zero_le_one)
    ((hm i₁).mul ((hm i₂).sub (hm' i₂)))
    (fun _ _ _ => rfl)
    (fun σ σ' hσ => by
      simp only [hσ i₁ (by simp), hσ i₂ (by simp)])
    (fun σ => by
      simp [Function.update_self, Function.update_of_ne hi, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ring)
    (fun σ => by
      rw [abs_mul]
      have h1 := hs1 (σ i₁ 0)
      have h2 := abs_sub (s (σ i₂ 0)) (s (σ i₂ 1))
      have h3 := hs1 (σ i₂ 0)
      have h4 := hs1 (σ i₂ 1)
      nlinarith [abs_nonneg (s (σ i₁ 0)), abs_nonneg (s (σ i₂ 0) - s (σ i₂ 1))])
  rw [Finset.card_pair hi] at key
  refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)) (key.trans
    (le_of_eq (by push_cast; ring)))
  dsimp only
  have hmem : ∀ i : ι, MemLp (fun x : ι → X => s (x i)) 2
      ((Measure.pi fun _ : ι => η).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) := fun i =>
    MemLp.of_bound (hs.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simpa using hs1 (x i))
  rw [← integral_pi_fin_two_mul_exp_sum_div_eq_covariance
    (μ := Measure.pi fun _ : ι => η) _ (hmem i₁) (hmem i₂)]
  have e1 := integral_pi_pi_comp_transpose (ι := ι) (κ := Fin 2) η
    (fun τ => s (τ 0 i₁) * (s (τ 0 i₂) - s (τ 1 i₂)) *
      Real.exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) (τ l)))
  have e2 := integral_pi_pi_comp_transpose (ι := ι) (κ := Fin 2) η
    (fun τ => 1 *
      Real.exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) (τ l)))
  simp only [one_mul] at e2 ⊢
  rw [e2.symm.trans (by rfl), ← e1]

/-- **The corollary (6.7), unconditional.** Under the high-temperature condition (6.10)
`16 γ₀ p E S e^{4S} ≤ 1`, there is a constant `K` depending only on `p` and `γ₀` such that, for
every system of `N` sites with rate `γ ≤ γ₀` and every two distinct sites,
`E |cov(s σ_{i₁}, s σ_{i₂})| ≤ K / N` for every measurable spin observable `s` with `|s| ≤ 1`
(on Ising spins `s = id`: `E |⟨σ₁σ₂⟩ - ⟨σ₁⟩⟨σ₂⟩| ≤ K / N`). The constant is
`K = 2 (2 B + K₀)` with `B = 4 p γ₀` and `K₀ = max 1 (4 p γ₀ (p (1 + γ₀) + 1))`. -/
theorem exists_integral_abs_covariance_le (p : ℕ) (γ₀ : ℝ) :
    ∃ K : ℝ, ∀ {X : Type w₁} {T : Type w₂} [MeasurableSpace X] [MeasurableSpace T]
      {θ : T → (Fin p → X) → ℝ}, Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν → ∀ (η : Measure X) [IsProbabilityMeasure η],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
      ∀ {i₁ i₂ : ι}, i₁ ≠ i₂ → ∀ {s : X → ℝ}, Measurable s → (∀ x, |s x| ≤ 1) →
        ∫ ω, |cov[fun x : ι → X => s (x i₁), fun x : ι → X => s (x i₂);
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))]|
          ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          K / Fintype.card ι :=
  ⟨2 * (2 * (4 * p * γ₀) + max 1 (4 * p * γ₀ * (p * (1 + γ₀) + 1))),
    fun hθm _ hSm hθ ν _ hU η _ h610 _ _ _ lam hlam _ _ hi _ hs hs1 =>
      (dilutedPropertyC_four_mul_of_sixteen_mul_le_one p hθm hSm hθ ν hU η h610
        (Fintype.card _)).integral_abs_covariance_le rfl lam hlam hi hs hs1⟩

/-- **The corollary (6.7) for Ising spins.** For spins `σ_i ∈ ℤˣ = {-1, 1}` with the uniform
measure, under (6.10),
`E |⟨σ_{i₁} σ_{i₂}⟩ - ⟨σ_{i₁}⟩ ⟨σ_{i₂}⟩| ≤ K / N`, where `K` depends only on `p` and `γ₀`; the
covariance is that of the Gibbs measure of the disorder. -/
theorem exists_integral_abs_covariance_le_units (p : ℕ) (γ₀ : ℝ) :
    ∃ K : ℝ, ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin p → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
      ∀ {i₁ i₂ : ι}, i₁ ≠ i₂ →
        ∫ ω, |cov[fun x : ι → ℤˣ => ((x i₁ : ℤ) : ℝ), fun x : ι → ℤˣ => ((x i₂ : ℤ) : ℝ);
            (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))]|
          ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          K / Fintype.card ι := by
  obtain ⟨K, hK⟩ := exists_integral_abs_covariance_le.{u, 0, w₂} p γ₀
  refine ⟨K, fun hθm _ hSm hθ ν _ hU h610 _ _ _ lam hlam _ _ hi => ?_⟩
  exact hK hθm hSm hθ ν hU (uniformOn (Set.univ : Set ℤˣ)) h610 lam hlam hi
    (s := fun x : ℤˣ => ((x : ℤ) : ℝ)) (measurable_of_countable _) (fun x => by
      rcases Int.units_eq_one_or x with rfl | rfl <;> simp)

end SpinGlasses
