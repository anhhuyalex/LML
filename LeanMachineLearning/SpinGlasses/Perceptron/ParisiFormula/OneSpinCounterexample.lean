/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternArrayCompactness
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternIntegrationByParts
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.SpinGlasses.Basic

/-!
# With one spin the empirical covariance does not concentrate

Proposition 6.2 of the paper says that in the array limit the diagonal `B_N(σ, σ)` of the empirical
covariance `B_N(σ, σ') = N⁻¹ ∑ a, u'(b_a(σ)) u'(b_a(σ'))` is a deterministic constant. The limit is
over systems whose number of spins `N` tends to infinity. This file shows that the statement is
false without that hypothesis.

Take `N = 1` for all systems, a fixed number `M ≥ 1` of patterns and an odd `u'`, for example the
derivative of an even smooth function with compact support. The field of the pattern `x_a` at
`σ ∈ {±1}` is `σ x_a`, so `B_1(σ, σ) = ∑ a, u'(x_a)²`. This does not depend on `σ`, so its law is
the same for every Gibbs measure and every perturbation of the energy. Unless `u' = 0` it is not a
constant, and then it is not a constant in any weak limit.

## Main results

* `SpinGlasses.not_ae_patternArray_one_spin_eq_const_of_tendsto`: in every weak limit of the arrays
  of systems with one spin, the diagonal of the covariance is not almost surely constant.
* `SpinGlasses.exists_tendsto_patternArray_one_spin_not_ae_eq_const`: such limits exist along a
  subsequence of any sequence of such systems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {M : ℕ} {u u' u'' : ℝ → ℝ}

/-- With one spin the field of a pattern `x` is `± x`, so the square of an odd function of the field
does not depend on the configuration. -/
theorem mul_self_comp_patternField_one (hodd : ∀ x, u' (-x) = -u' x) (σ : Fin 1 → ℤˣ)
    (x : Fin 1 → ℝ) :
    u' patternField[1, σ, x] * u' patternField[1, σ, x] = u' (x 0) * u' (x 0) := by
  rcases Int.units_eq_one_or (σ 0) with h | h <;> simp [dotProduct, h, hodd]

/-- For an odd continuous `u' ≠ 0`, the sum `∑ a, u'(x_a)²` over `M ≥ 1` standard Gaussian numbers
is not almost surely constant. -/
theorem not_ae_sum_mul_self_eq_const (hM : M ≠ 0) (hu'c : Continuous u')
    (hodd : ∀ x, u' (-x) = -u' x) (hne : ∃ x, u' x ≠ 0) (c : ℝ) :
    ¬ ∀ᵐ x ∂patternLaw[M, 1], ∑ a, u' (x a 0) * u' (x a 0) = c := by
  intro h
  have : (Measure.pi fun _ : Fin 1 => gaussianReal 0 1).IsOpenPosMeasure := inferInstance
  have hall := (Continuous.ae_eq_iff_eq (patternLaw[M, 1])
    (f := fun x => ∑ a, u' (x a 0) * u' (x a 0)) (g := fun _ => c) (by fun_prop)
    continuous_const).1 h
  have h0 : u' 0 = 0 := by linarith [hodd 0, congrArg u' (neg_zero (G := ℝ))]
  obtain ⟨t, ht⟩ := hne
  have h1 := congrFun hall fun _ _ => 0
  have h2 := congrFun hall fun _ _ => t
  simp only [h0, mul_zero, Finset.sum_const_zero] at h1
  simp only [← h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_eq_zero,
    Nat.cast_eq_zero, hM, ht, or_self] at h2

/-- **Without `N → ∞` the diagonal of the covariance is random.** Consider perceptrons with one
spin, `M ≥ 1` patterns, an energy `∑ a, u(b_a(σ)) + H(q, σ)` with any independent `H`, and an odd
continuous `u' ≠ 0`. In every weak limit of the laws of the sampled arrays, the diagonal `B₁₁` of
the empirical covariance is not almost surely constant. So the conclusion `B₁₁ = a_d` of
Proposition 6.2 fails. -/
theorem not_ae_patternArray_one_spin_eq_const_of_tendsto (hM : M ≠ 0) (hu : Continuous u)
    (hu'c : Continuous u') (hodd : ∀ x, u' (-x) = -u' x) (hne : ∃ x, u' x ≠ 0)
    (hu''m : Measurable u'') {ι : Type*} {l : Filter ι} [l.NeBot] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
    {H : ∀ i, Ω i → (Fin 1 → ℤˣ) → ℝ} (hH : ∀ i σ, Measurable fun q => H i q σ)
    {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M, 1].prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin 1 → ℤˣ =>
          ∑ b, u patternField[1, σ, ω.1 b] + H i ω.2 σ).map fun σ =>
            patternArray[1, u', u'', ω.1, σ])
    (hlim : Tendsto Λ l (𝓝 Λ')) (c : ℝ) :
    ¬ ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), (X.1 0 0).2 = c := by
  have hB : Continuous fun X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) => (X.1 0 0).2 := by fun_prop
  have hS : Measurable fun x : Fin M → Fin 1 → ℝ => ∑ a, u' (x a 0) * u' (x a 0) := by fun_prop
  -- the law of the diagonal is the same for all `i`, so it is also its law in the limit
  have hmap (i : ι) : (Λ i).map (fun X => (X.1 0 0).2) =
      (patternLaw[M, 1]).toProbabilityMeasure.map fun x => ∑ a, u' (x a 0) * u' (x a 0) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, hΛ i,
      Measure.map_bind_map_eq_map_of_ae (Measure.measurable_infinitePi_const
        (measurable_count_tilted _ fun σ => by have := hH i σ; fun_prop))
        (by fun_prop) hB.measurable (hS.comp measurable_fst)
        (.of_forall fun ω => .of_forall fun σ => by
          simp only [mul_self_comp_patternField_one hodd]; simp),
      ← Measure.map_map hS measurable_fst]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  have h := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Λ Λ' hlim hB)
    (tendsto_const_nhds.congr fun i => (hmap i).symm)
  have h' : (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X => (X.1 0 0).2) =
      patternLaw[M, 1].map fun x => ∑ a, u' (x a 0) * u' (x a 0) :=
    congrArg ProbabilityMeasure.toMeasure h
  intro hc
  refine not_ae_sum_mul_self_eq_const hM hu'c hodd hne c ?_
  rw [← ae_map_iff (p := fun y => y = c) hS.aemeasurable (measurableSet_singleton c), ← h']
  exact (ae_map_iff hB.measurable.aemeasurable (measurableSet_singleton c)).2 hc

/-- **The counterexample to Proposition 6.2 without `N → ∞`.** For any sequence of perceptrons with
one spin and `M ≥ 1` patterns, and an odd continuous `u' ≠ 0` with `u'` and `u'' - x u'` bounded,
the laws of the sampled arrays converge along a subsequence, and the diagonal `B₁₁` of the limit is
not almost surely constant. The additional energy `H i` is arbitrary, for example the perturbation
with any parameters and any scale. -/
theorem exists_tendsto_patternArray_one_spin_not_ae_eq_const (hM : M ≠ 0) (hu : Continuous u)
    (hu'c : Continuous u') (hodd : ∀ x, u' (-x) = -u' x) (hne : ∃ x, u' x ≠ 0)
    (hu''m : Measurable u'') {D₁ D₂ : ℝ} (hu'b : ∀ x, |u' x| ≤ D₁)
    (hgb : ∀ x, |u'' x - x * u' x| ≤ D₂) {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
    {H : ∀ i, Ω i → (Fin 1 → ℤˣ) → ℝ} (hH : ∀ i σ, Measurable fun q => H i q σ)
    {Λ : ℕ → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M, 1].prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin 1 → ℤˣ =>
          ∑ b, u patternField[1, σ, ω.1 b] + H i ω.2 σ).map fun σ =>
            patternArray[1, u', u'', ω.1, σ]) :
    ∃ (θ : ℕ → ℕ) (Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), StrictMono θ ∧
      Tendsto (Λ ∘ θ) atTop (𝓝 Λ') ∧
      ∀ c, ¬ ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), (X.1 0 0).2 = c := by
  obtain ⟨θ, Λ', hθ, hlim⟩ := exists_tendsto_subseq_patternArray (N := fun _ => 1)
    (M := fun _ => M) (A := M) (fun _ => isTypedGaussianField_patternField 1)
    (fun _ σ σ' => abs_inv_mul_units_dotProduct_le_one (by simp) σ σ') (fun _ => by simp) hH
    (u := fun _ => u) (u' := fun _ => u') (u'' := fun _ => u'')
    (hu.measurable.comp measurable_snd) (hu'c.measurable.comp measurable_snd)
    (hu''m.comp measurable_snd) (fun _ => hu'b) (fun _ => hgb) hΛ
  exact ⟨θ, Λ', hθ, hlim, fun c => not_ae_patternArray_one_spin_eq_const_of_tendsto hM hu hu'c hodd
    hne hu''m (fun i => hH (θ i)) (fun i => hΛ (θ i)) hlim c⟩

end SpinGlasses
