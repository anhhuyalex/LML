/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlapLaw
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlap
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.MonomialBound
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.CorrelatedMeanContinuity
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.MomentConvergence
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoAtTopOfRatio
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ActivationMinimizerUniqueness
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternGhirlandaGuerra
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternSelection
public import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# The law of all overlaps in the presence of weak patterns

This file proves that the law of the infinite array of overlaps `R(σˡ, σˡ')` of replicas of the
Ising perceptron converges, if the weak patterns select one minimizer `p₀` of the variational
problem (`IsSelectedMinimizer`). This is true if the minimizer is unique. The Gibbs measure contains
extra patterns with weak activation functions `ε u`, and `ε → 0` after `N → ∞`. The limit `Γ` is the
only law of a Gram array with the Ghirlanda–Guerra identities such that one overlap has the law of
`p₀`. Such a law exists by `IsMonotonePath.exists_isGhirlandaGuerraOverlapLaw`. By Panchenko's
theorem, `Γ` is ultrametric (`IsGhirlandaGuerraOverlapLaw.ae_min_le`). So the perceptron satisfies
the ultrametric picture of the phase without replica symmetry in this limit.

The proof uses three facts:

* The weak patterns imply the Ghirlanda–Guerra identities for their own overlap functions
  (`WeakPatternGhirlandaGuerra.lean`). The dense span of these functions gives the identities for
  all continuous functions.
* The law of one overlap converges to the law of `p₀` (`WeakPatternOverlapLaw.lean`).
* The law of one overlap and the identities determine the law of the array.

The limit is along the curried filter `(𝓝[≠] 0).curry atTop` of the pairs `(ε, N)`. By
`Filter.Tendsto.exists_seq_tendsto_of_curry` there is also one sequence `ε = e N → 0` with this
limit.

## Main results

* `SpinGlasses.tendsto_ghirlandaGuerra_defect_overlapArray_weak`: the Ghirlanda–Guerra identities in
  the limit.
* `SpinGlasses.tendsto_overlapArray_pow_weak_patterns_of_dense_span`: the convergence of the law of
  the array of the powers `R ^ d` of the overlaps.
* `SpinGlasses.tendsto_overlapArray_weak_patterns_of_dense_span`: the case `d = 1`.
* `SpinGlasses.exists_strength_tendsto_overlapArray_pow_of_dense_span` and, for `d = 1`,
  `SpinGlasses.exists_strength_tendsto_overlapArray_of_dense_span`: every integrable activation, for
  strengths of the weak patterns that are arbitrarily close to `1`. There is no hypothesis on the
  minimizers.
* `SpinGlasses.exists_tendsto_overlapArray_of_convexOn`: convex Lipschitz activation functions,
  without a hypothesis on the minimizer.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.7, has the
  corresponding result for mixed `p`-spin models. It is formalized in `GenericModels.lean`, theorem
  `exists_overlap_law_tendsto_and_parisiFunctionalOfLaw_eq_parisiInfimum`. The book does not treat
  the perceptron. The abstract results of the book on the Ghirlanda–Guerra identities (Sections 2.4
  and 3.6) are imported here from their formalization and not proved again.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
  [IsProbabilityMeasure ν] {f u K : Θ → ℝ → ℝ} {B α : ℝ} {M : ℕ → ℕ} {p₀ : ℝ → ℝ} {i : Θ} {d : ℕ}

/-- The mean of a function of one entry, for the array and for two replicas. The entries are the
values of a function `κ` of two replicas. -/
private theorem integral_entry_overlapArray {F : Θ → ℝ → ℝ} (hF : Measurable (uncurry F)) (N m : ℕ)
    (κ : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ) {Λ : Measure (ℕ → ℕ → ℝ)}
    (hΛ : Λ = ((Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]).bind fun x =>
      Measure.infinitePi fun _ : ℕ => typedGibbs[N, F, x]).map fun σ l l' => κ (σ l) (σ l'))
    (ψ : C(Icc (-1 : ℝ) 1, ℝ)) :
    ∫ R, entry[ψ, R 0 1] ∂Λ = ∫ x, ∫ σ, ∫ σ', entry[ψ, κ σ σ'] ∂typedGibbs[N, F, x]
      ∂typedGibbs[N, F, x] ∂(Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]) := by
  have h := integral_map_bind_infinitePi (measurable_typedGibbs_patterns hF N m)
    (measurable_of_finite (uncurry κ)) hΛ (m := 2)
    (g := fun R => entry[ψ, R 0 1]) (Continuous.stronglyMeasurable (by fun_prop)) (C := ‖ψ‖)
    fun σ => ψ.norm_coe_le_norm _
  refine h.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  exact integral_pi_fin_two _ fun σ σ' : Fin N → ℤˣ => entry[ψ, κ σ σ']

/-- The powers of the overlaps are a positive semidefinite kernel with the diagonal `1`. -/
private theorem posSemidef_overlap_pow_and_apply_self {N : ℕ} (hN : N ≠ 0) (d : ℕ) :
    (Matrix.of fun σ τ : Fin N → ℤˣ => overlap[N, σ, τ] ^ d).PosSemidef ∧
      ∀ σ : Fin N → ℤˣ, overlap[N, σ, σ] ^ d = 1 :=
  ⟨(Matrix.posSemidef_of_const_mul_dotProduct (c := (N : ℝ)⁻¹)
    (fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ)) (by positivity)).hadamard_pow d, fun σ => by
    rw [inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hN), one_pow]⟩

/-- The defect in the Ghirlanda–Guerra identities for the law of the array is the negative of the
replica form of the defect. The entries of the array are the values of a positive semidefinite
function `κ` of two replicas. A constant `c` can be subtracted from the function of the entry. -/
private theorem ghirlandaGuerra_defect_overlapArray_eq {F : Θ → ℝ → ℝ}
    (hF : Measurable (uncurry F)) {N : ℕ} (M : ℕ) {κ : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ}
    (hκ : (Matrix.of κ).PosSemidef) (hκ1 : ∀ σ, κ σ σ = 1) {Λ : Measure (ℕ → ℕ → ℝ)}
    (hΛ : Λ = ((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).bind fun x =>
      Measure.infinitePi fun _ : ℕ => typedGibbs[N, F, x]).map fun σ l l' => κ (σ l) (σ l'))
    {n : ℕ} (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ)
    (ψ : C(Icc (-1 : ℝ) 1, ℝ)) (c : ℝ) {k : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ}
    (hψ : ∀ σ τ, entry[ψ, κ σ τ] = k σ τ) :
    (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j n] ∂Λ -
        ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂Λ) * (∫ R, entry[ψ, R 0 1] ∂Λ) +
          ∑ k ∈ Finset.univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j k] ∂Λ) =
      -(∫ x, ∫ τ : Option (Fin n) → Fin N → ℤˣ,
          (∏ e, κ (τ (some e.val.1)) (τ (some e.val.2)) ^ m e) *
          (∑ r ∈ Finset.univ.erase j, (k (τ (some j)) (τ (some r)) - c) -
            n * (k (τ (some j)) (τ none) - c))
          ∂(Measure.pi fun _ => typedGibbs[N, F, x])
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) +
        (∫ x, ∫ τ, ∏ e, κ (τ e.val.1) (τ e.val.2) ^ m e
          ∂(Measure.pi fun _ : Fin n => typedGibbs[N, F, x])
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])) *
          ∫ x, ∫ τ, (k (τ 0) (τ 1) - c)
            ∂(Measure.pi fun _ : Fin 2 => typedGibbs[N, F, x])
            ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])) := by
  have hG := measurable_typedGibbs_patterns hF N M
  obtain ⟨hΛp, hΛs, -⟩ := annealed_gram_array hG (measurable_of_finite _) hκ
    (measurableSet_singleton 1) hκ1 hΛ
  obtain ⟨D, hD, hD1, -⟩ := exists_continuousLinearMap_eq_ghirlandaGuerra_defect (μ := Λ)
    (fun k k' _ => hΛs.mono fun R hR => by
      simpa using hR.1.norm_le_one_of_apply_self_eq_one (hR.2 k) (hR.2 k')) j m
  let ψ' : C(Icc (-1 : ℝ) 1, ℝ) := ψ - c • 1
  have hψ' (σ τ : Fin N → ℤˣ) : entry[ψ', κ σ τ] = k σ τ - c := by
    simp [ψ', hψ]
  have e : D ψ' = D ψ := by simp [ψ', hD1]
  rw [← hD, ← e, hD]
  have e2 := integral_pi_ghirlandaGuerra_defect_eq hG (measurable_of_finite (uncurry κ)) hΛ j
    (f := fun R => ∏ q, R q ^ m q) (ψ := fun r => entry[ψ', r]) (by fun_prop) (by fun_prop)
    (C := 1) (D := ‖ψ'‖) (fun σ => Finset.abs_prod_pow_le_one _
      (fun q _ => by simpa using hκ.norm_le_one_of_apply_self_eq_one (hκ1 _) (hκ1 _)) _)
    fun σ τ => ψ'.norm_coe_le_norm _
  simp only [hψ'] at e2
  exact (neg_eq_iff_eq_neg.2 e2).symm

omit [IsProbabilityMeasure ν] in
/-- The condition on the dense span for the exponent `d = 1`. -/
private theorem dense_span_overlapFunction_pow_one
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) |
      ∃ θ, ν.real {θ} ≠ 0 ∧ ∀ r, ψ r = K θ r}) : Set C(Icc (-1 : ℝ) 1, ℝ))) :
    Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) |
      ∃ θ, ν.real {θ} ≠ 0 ∧ ∀ r ∈ Icc (-1 : ℝ) 1, entry[ψ, r ^ 1] = K θ r}) :
        Set C(Icc (-1 : ℝ) 1, ℝ)) := by
  refine hd.mono (Submodule.span_mono (insert_subset_insert ?_))
  rintro ψ ⟨θ, hθ, h⟩
  exact ⟨θ, hθ, fun r hr => by rw [pow_one, projIcc_of_mem _ hr, h]⟩

variable [MeasurableSingletonClass Θ]

omit [IsProbabilityMeasure ν] [MeasurableSingletonClass Θ] in
/-- **Centered weak functions.** The functions `u θ - 𝔼 u θ (G)` are measurable, they are bounded by
`2 B` and have Gaussian mean zero, and the overlap function of `u θ` changes by the constant
`(𝔼 u θ (G))²`. -/
theorem centered_weak_properties (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B) :
    Measurable (uncurry fun θ x => u θ x - ∫ y, u θ y ∂gaussianReal 0 1) ∧
      (∀ θ x, |u θ x - ∫ y, u θ y ∂gaussianReal 0 1| ≤ 2 * B) ∧
      (∀ θ, ∫ x, (u θ x - ∫ y, u θ y ∂gaussianReal 0 1) ∂gaussianReal 0 1 = 0) ∧
      ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, (u θ z.1 - ∫ y, u θ y ∂gaussianReal 0 1) *
        (u θ (r * z.1 + √(1 - r ^ 2) * z.2) - ∫ y, u θ y ∂gaussianReal 0 1)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
        ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) -
            (∫ y, u θ y ∂gaussianReal 0 1) ^ 2 := by
  have hL (θ : Θ) : MemLp (u θ) 2 (gaussianReal 0 1) :=
    .of_bound hu.of_uncurry_left.aestronglyMeasurable B (ae_of_all _ (hB θ))
  refine ⟨hu.sub (hu.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst),
    fun θ x => (abs_sub _ _).trans ((add_le_add (hB θ x)
      (abs_integral_le_of_forall_abs_le _ (hB θ))).trans_eq (two_mul B).symm), fun θ => ?_,
    fun θ r hr => (integral_sub_mul_sub_gaussianReal_correlated (hL θ) (hL θ) hr rfl rfl).trans
      (congrArg _ (sq _).symm)⟩
  rw [integral_sub ((hL θ).integrable one_le_two) (integrable_const _)]
  simp

omit [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
/-- The Gibbs measure does not change if the weak functions are centered. -/
private theorem typedGibbs_centered_weak {N m : ℕ} (ε : ℝ) (x : Fin m → Θ × (Fin N → ℝ)) :
    typedGibbs[N, fun θ x => f θ x + ε * (u θ x - ∫ y, u θ y ∂gaussianReal 0 1), x] =
      typedGibbs[N, fun θ x => f θ x + ε * u θ x, x] := by
  rw [← typedGibbs_add_type (fun θ x => f θ x + ε * u θ x)
    fun θ => -(ε * ∫ y, u θ y ∂gaussianReal 0 1)]
  simp only [sub_eq_add_neg, mul_add, mul_neg, add_assoc]

/-- **The Ghirlanda–Guerra identities for the law of the array, from the concentration of the weak
energy.** For every `q` let there be `M q → ∞` patterns in the dimension `N q`, whose types have the
law `ν q`, with the activation functions `f + ε q u`, where `ε q → 0`. Let the type `i` have at
least the probability `p > 0`, let `f i = 0`, and let the continuous function `ψ` satisfy
`ψ (r ^ d) = K i r` for the overlap function `K i` of `u i`. Suppose that the energy of the patterns
of the type `i`, with the centered functions `u i - 𝔼 u i (G)`, fluctuates by less than the order
`M |ε|`. Then the identities for `ψ` and all monomials of the powers `R ^ d` of the overlaps of `n`
replicas hold in the limit. -/
theorem tendsto_ghirlandaGuerra_defect_overlapArray_of_tendsto_weak_energy {ι : Type*}
    {l : Filter ι} {ν : ι → Measure Θ} [∀ q, IsProbabilityMeasure (ν q)] {ε : ι → ℝ} {N M : ι → ℕ}
    {p : ℝ} (hf : Measurable (uncurry f)) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u i z.1 * u i (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K i r) (hε : Tendsto ε l (𝓝[≠] 0))
    (hN : ∀ᶠ q in l, N q ≠ 0) (hM : Tendsto M l atTop) (hp : 0 < p)
    (hi : ∀ᶠ q in l, p ≤ (ν q).real {i}) (hfi : f i = 0) {ψ : C(Icc (-1 : ℝ) 1, ℝ)}
    (hψ : ∀ r ∈ Icc (-1 : ℝ) 1, entry[ψ, r ^ d] = K i r)
    (hc : Tendsto (fun q => (∫ x, ∫ σ, |∑ a, typedEnergy[N q, fun θ x =>
            ({i} : Set Θ).indicator 1 θ * (u θ x - ∫ y, u θ y ∂gaussianReal 0 1)] σ (x a) -
          ∫ x, ∫ σ, ∑ a, typedEnergy[N q, fun θ x =>
              ({i} : Set Θ).indicator 1 θ * (u θ x - ∫ y, u θ y ∂gaussianReal 0 1)] σ (x a)
            ∂typedGibbs[N q, fun θ x => f θ x + ε q * (u θ x - ∫ y, u θ y ∂gaussianReal 0 1), x]
            ∂(Measure.pi fun _ : Fin (M q + 1) => typedPatternLaw[ν q, N q])|
        ∂typedGibbs[N q, fun θ x => f θ x + ε q * (u θ x - ∫ y, u θ y ∂gaussianReal 0 1), x]
        ∂(Measure.pi fun _ : Fin (M q + 1) => typedPatternLaw[ν q, N q])) /
          ((M q + 1 : ℝ) * |ε q|)) l (𝓝 0))
    {Λ : ι → Measure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, Λ q = ((Measure.pi fun _ : Fin (M q) => typedPatternLaw[ν q, N q]).bind fun x =>
      Measure.infinitePi fun _ : ℕ => typedGibbs[N q, fun θ x => f θ x + ε q * u θ x, x]).map
        fun σ l l' => overlap[N q, σ l, σ l'] ^ d)
    (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ) :
    Tendsto (fun q => (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j n] ∂(Λ q) -
        ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂(Λ q)) * (∫ R, entry[ψ, R 0 1] ∂(Λ q)) +
          ∑ k ∈ Finset.univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j k] ∂(Λ q)))
      l (𝓝 0) := by
  obtain ⟨hvm, hvB, hv0, hvK⟩ := centered_weak_properties hu hB
  have key := tendsto_ghirlandaGuerra_defect_of_tendsto_weak_energy (i := i) (M := M)
    (u := fun θ x => u θ x - ∫ y, u θ y ∂gaussianReal 0 1)
    (K := fun θ r => K θ r - (∫ y, u θ y ∂gaussianReal 0 1) ^ 2) hf hvm hvB
    (fun r hr => by rw [hvK i r hr, hK r hr]) hε hN hM hp hi hfi (hv0 i) hc j
    (Φ := fun q σ => ∏ e : {p : Fin n × Fin n // p.1 ≠ p.2},
      (overlap[N q, σ e.val.1, σ e.val.2] ^ d) ^ m e)
    fun q σ => Finset.abs_prod_pow_le_one _ (fun e _ => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.2 (overlap_mem_Icc _ _))) _
  simp only [typedGibbs_centered_weak, Fintype.card_fin] at key
  refine (neg_zero (G := ℝ) ▸ key.neg).congr' (hN.mono fun q hq => ?_)
  have h := ghirlandaGuerra_defect_overlapArray_eq (F := fun θ x => f θ x + ε q * u θ x)
    (hf.add (hu.const_mul (ε q))) (M q) (posSemidef_overlap_pow_and_apply_self hq d).1
    (posSemidef_overlap_pow_and_apply_self hq d).2 (hΛ q) j m ψ ((∫ y, u i y ∂gaussianReal 0 1) ^ 2)
    (k := fun σ τ => K i overlap[N q, σ, τ]) fun σ τ => hψ _ (overlap_mem_Icc σ τ)
  exact h.symm

/-- **The Ghirlanda–Guerra identities for the law of the array.** Let `p₀` be the minimizer of the
variational problem for `f` that the weak patterns select. Let the type `i` have positive
probability, and let the continuous function `ψ` be the overlap function `K i` of `u i`. Then the
identities for `ψ` and all monomials of the overlaps of `n` replicas hold in the limit. -/
theorem tendsto_ghirlandaGuerra_defect_overlapArray_weak
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hp₀ : IsSelectedMinimizer ν f K α p₀) (hi : ν.real {i} ≠ 0) {ψ : C(Icc (-1 : ℝ) 1, ℝ)}
    (hψ : ∀ r ∈ Icc (-1 : ℝ) 1, entry[ψ, r ^ d] = K i r)
    {Λ : ℝ × ℕ → Measure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, Λ q = ((Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]).bind fun x =>
      Measure.infinitePi fun _ : ℕ => typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
        fun σ l l' => overlap[q.2, σ l, σ l'] ^ d)
    (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ) :
    Tendsto (fun q => (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j n] ∂(Λ q) -
        ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂(Λ q)) * (∫ R, entry[ψ, R 0 1] ∂(Λ q)) +
          ∑ k ∈ Finset.univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j k] ∂(Λ q)))
      ((𝓝[≠] 0).curry atTop) (𝓝 0) := by
  have hle : (𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ 𝓝[≠] 0 ×ˢ atTop := curry_le_prod
  have hN0 : ∀ᶠ q : ℝ × ℕ in (𝓝[≠] 0).curry atTop, q.2 ≠ 0 :=
    (tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0)
  rcases (hfu i).symm with hui | hfi
  · refine tendsto_const_nhds.congr' (hN0.mono fun q hq => ?_)
    have h (σ τ : Fin q.2 → ℤˣ) : K i overlap[q.2, σ, τ] = 0 := by
      rw [← hK i _ (overlap_mem_Icc σ τ)]; simp [hui]
    refine Eq.trans ?_ (ghirlandaGuerra_defect_overlapArray_eq
      (hf.add_const_mul hu hB q.1).measurable (M q.2) (posSemidef_overlap_pow_and_apply_self hq d).1
        (posSemidef_overlap_pow_and_apply_self hq d).2 (hΛ q) j m ψ 0
          (k := fun σ τ => K i overlap[q.2, σ, τ]) fun σ τ => hψ _ (overlap_mem_Icc σ τ)).symm
    simp [h]
  obtain ⟨hvm, hvB, -, hvK⟩ := centered_weak_properties hu hB
  have hc2 : Integrable (fun θ => (∫ y, u θ y ∂gaussianReal 0 1) ^ 2) ν :=
    .of_bound (hu.stronglyMeasurable.integral_prod_right'.measurable.pow_const
      2).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun θ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (abs_integral_le_of_forall_abs_le _ (hB θ)) 2)
  have hc := tendsto_integral_integral_abs_sub_weak_singleton (ν := ν) (i := i) (M := M)
    (u := fun θ x => u θ x - ∫ y, u θ y ∂gaussianReal 0 1)
    (K := fun θ r => K θ r - (∫ y, u θ y ∂gaussianReal 0 1) ^ 2) hf
    (fun θ => (hfu θ).imp_right fun h => by funext x; simp [h]) hvm hvB
    (fun θ r hr => by rw [hvK θ r hr, hK θ r hr]) hα hM (hp₀.sub_const hu hB hK hc2)
  exact tendsto_ghirlandaGuerra_defect_overlapArray_of_tendsto_weak_energy (ν := fun _ => ν)
    (ε := Prod.fst) (N := Prod.snd) (M := fun q => M q.2) hf.measurable hu hB (hK i)
    (tendsto_fst.mono_left hle) hN0 ((tendsto_id.atTop_of_tendsto_natCast_div hα hM).comp
      (tendsto_snd.mono_left hle)) (measureReal_nonneg.lt_of_ne' hi) (.of_forall fun _ => le_rfl)
    hfi hψ hc hΛ n j m

omit [MeasurableSingletonClass Θ] in
/-- **The law of the powers of all overlaps converges, from a set of test functions.** For every `q`
let `Λ q` be the law of the powers `R(σˡ, σˡ') ^ d` of the overlaps of infinitely many replicas, for
`M q` patterns in the dimension `N q` with the activation functions `F q`, whose types have the law
`ν q`. Let `S` be a set of continuous functions whose span with the constant `1` is dense in
`C([-1, 1], ℝ)`. For every `ψ ∈ S` suppose that `𝔼⟨ψ(R₁₂ ^ d)⟩ → ∫ ψ(p₀(r) ^ d) dr` and that the
Ghirlanda–Guerra identities for `ψ` hold in the limit. Let `Γ` be the law of a Gram array with the
Ghirlanda–Guerra identities such that one entry has the law of `p₀ ^ d`. Then `Λ → Γ`. -/
theorem tendsto_overlapArray_pow_of_dense_span {ι : Type*} {l : Filter ι} [l.NeBot]
    {ν : ι → Measure Θ} [∀ q, IsProbabilityMeasure (ν q)] {F : ι → Θ → ℝ → ℝ} {N M : ι → ℕ}
    (hF : ∀ q, Measurable (uncurry (F q))) (hN : ∀ᶠ q in l, N q ≠ 0)
    {S : Set C(Icc (-1 : ℝ) 1, ℝ)}
    (hd : Dense (Submodule.span ℝ (insert 1 S) : Set C(Icc (-1 : ℝ) 1, ℝ)))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure)
    (hq : IsQuantilePath Γ.toMeasure fun s => p₀ s ^ d)
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q) => typedPatternLaw[ν q, N q]).bind
      fun x => Measure.infinitePi fun _ : ℕ => typedGibbs[N q, F q, x]).map
        fun σ l l' => overlap[N q, σ l, σ l'] ^ d)
    (hone : ∀ ψ ∈ S, Tendsto (fun q => ∫ x, ∫ σ, ∫ σ', entry[ψ, overlap[N q, σ, σ'] ^ d]
      ∂typedGibbs[N q, F q, x] ∂typedGibbs[N q, F q, x]
        ∂(Measure.pi fun _ : Fin (M q) => typedPatternLaw[ν q, N q])) l
          (𝓝 (∫ r in (0 : ℝ)..1, entry[ψ, p₀ r ^ d])))
    (hGG : ∀ (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ), ∀ ψ ∈ S,
      Tendsto (fun q =>
        (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j n] ∂(Λ q).toMeasure -
          ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂(Λ q).toMeasure) *
            (∫ R, entry[ψ, R 0 1] ∂(Λ q).toMeasure) +
            ∑ k ∈ Finset.univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j k]
              ∂(Λ q).toMeasure)) l (𝓝 0)) :
    Tendsto Λ l (𝓝 Γ) := by
  have hlaw : ∀ᶠ q in l, (∀ᵐ R ∂(Λ q).toMeasure, (Matrix.of R).PosSemidef ∧ ∀ k, R k k = 1) ∧
      ∀ e : ℕ → ℕ, Injective e →
        (Λ q).toMeasure.map (fun R k k' => R (e k) (e k')) = (Λ q).toMeasure :=
    hN.mono fun q hq => (annealed_gram_array (measurable_typedGibbs_patterns (hF q) _ _)
      (measurable_of_finite _) (posSemidef_overlap_pow_and_apply_self hq d).1
      (measurableSet_singleton 1) (posSemidef_overlap_pow_and_apply_self hq d).2 (hΛ q)).2
  obtain ⟨Γ', hΓ', hlim, hint⟩ := exists_tendsto_isGhirlandaGuerraOverlapLaw_of_dense_span
    (hlaw.mono fun _ h => h.1) (hlaw.mono fun _ h => h.2) hd (fun ψ hψ => (hone ψ hψ).congr fun q =>
      (integral_entry_overlapArray (hF q) _ _ (fun σ σ' => overlap[N q, σ, σ'] ^ d) (hΛ q) ψ).symm)
    hGG
  convert hlim
  refine ProbabilityMeasure.toMeasure_injective (hΓ.eq_of_dense_span hΓ' hd fun ψ hψ => ?_)
  rw [hint ψ hψ]
  exact (hq.integral_comp (φ := fun r => entry[ψ, r])
    (Continuous.stronglyMeasurable (by fun_prop))).symm

/-- **The law of the powers of all overlaps converges.** Let `f θ = 0` or `u θ = 0` for every type,
and let `u` be bounded with the overlap functions `K θ`. Let `d` be an exponent. Consider the
continuous functions `ψ` on `[-1, 1]` with `ψ (r ^ d) = K θ r` for a type `θ` of positive
probability. Suppose that these functions and the constant `1` have a dense span in `C([-1, 1], ℝ)`.
Let `p₀` be the minimizer of the variational problem for `f` that the weak patterns select. Let `Γ`
be the law of a Gram array with the Ghirlanda–Guerra identities such that one entry has the law of
`p₀ ^ d`; there is exactly one such law. Let `Λ (ε, N)` be the law of the powers `R(σˡ, σˡ') ^ d` of
the overlaps of infinitely many replicas for the activation functions `f + ε u`. Then
`Λ (ε, N) → Γ`, first for `N → ∞` and then for `ε → 0`. For `d = 2` even weak functions are enough.
-/
theorem tendsto_overlapArray_pow_weak_patterns_of_dense_span
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) |
      ∃ θ, ν.real {θ} ≠ 0 ∧ ∀ r ∈ Icc (-1 : ℝ) 1, entry[ψ, r ^ d] = K θ r}) :
        Set C(Icc (-1 : ℝ) 1, ℝ))) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hp₀ : IsSelectedMinimizer ν f K α p₀) {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure)
    (hq : IsQuantilePath Γ.toMeasure fun s => p₀ s ^ d)
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]).bind
      fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l'] ^ d) :
    Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  have hN0 : ∀ᶠ q : ℝ × ℕ in (𝓝[≠] 0).curry atTop, q.2 ≠ 0 :=
    (tendsto_snd.mono_left curry_le_prod).eventually (eventually_ne_atTop 0)
  refine tendsto_overlapArray_pow_of_dense_span
    (fun q : ℝ × ℕ => (hf.add_const_mul hu hB q.1).measurable) hN0 hd hΓ hq hΛ ?_ ?_
  · rintro ψ ⟨θ, hθ, hψ⟩
    have e : ∫ r in (0 : ℝ)..1, entry[ψ, p₀ r ^ d] = ∫ r in (0 : ℝ)..1, K θ (p₀ r) :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun r hr =>
        hψ _ (Icc_subset_Icc_left (by norm_num) (hp₀.isMonotonePath.mem_Icc r hr))
    rw [e]
    simpa only [hψ _ (overlap_mem_Icc _ _)] using
      hp₀.tendsto_integral_overlap hf hfu hu hB hK hα hM hθ
  · rintro n j m ψ ⟨θ, hθ, hψ⟩
    exact tendsto_ghirlandaGuerra_defect_overlapArray_weak hf hfu hu hB hK hα hM hp₀ hθ hψ hΛ n j m

/-- **The law of all overlaps converges.** Let `f`, `u` and `K` be as in
`tendsto_integral_comp_overlap_weak_patterns_of_dense_span`: `f θ = 0` or `u θ = 0` for every type,
the function `u` is bounded, and the overlap functions `K θ` of the types of positive probability
and the constant `1` have a dense span in `C([-1, 1], ℝ)`. Let `p₀` be the minimizer of the
variational problem for `f` that the weak patterns select. Let `Γ` be the law of a Gram array with
the Ghirlanda–Guerra identities such that one entry has the law of `p₀`; there is exactly one such
law. Let `Λ (ε, N)` be the law of the overlaps of infinitely many replicas for the activation
functions `f + ε u`. Then `Λ (ε, N) → Γ`, first for `N → ∞` and then for `ε → 0`. -/
theorem tendsto_overlapArray_weak_patterns_of_dense_span
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) |
      ∃ θ, ν.real {θ} ≠ 0 ∧ ∀ r, ψ r = K θ r}) : Set C(Icc (-1 : ℝ) 1, ℝ))) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hp₀ : IsSelectedMinimizer ν f K α p₀) {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure) (hq : IsQuantilePath Γ.toMeasure p₀)
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]).bind
      fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l']) :
    Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  exact tendsto_overlapArray_pow_weak_patterns_of_dense_span (d := 1) hf hfu hu hB hK
    (dense_span_overlapFunction_pow_one hd) hα hM hp₀ hΓ
    (by simpa only [pow_one] using hq) (by simpa only [pow_one] using hΛ)

/-- **The law of the powers of all overlaps for almost equal strengths, without a hypothesis on the
minimizers.** Let `f` be an integrable activation, and let `u` be bounded weak functions with
`f θ = 0` or `u θ = 0` for every type. Suppose that the constant `1` and the continuous functions
`ψ` with `ψ (r ^ d) = K θ r` for a type `θ` of positive probability have a dense span in
`C([-1, 1], ℝ)`. Then for each `δ > 0` there are strengths `v > 0` with `|v - 1| ≤ δ` and a
minimizer `p₀` of the variational problem for `f`, such that the law of the powers `R(σˡ, σˡ') ^ d`
of the overlaps for the activation functions `f θ + ε v θ u θ` converges to the law `Γ` with the
Ghirlanda–Guerra identities and the quantile path `p₀ ^ d`. The strengths depend on `f`, `u`, `α`
and `δ`, but not on the sizes. If there are several minimizers, `p₀` can depend on the strengths. -/
theorem exists_strength_tendsto_overlapArray_pow_of_dense_span
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) |
      ∃ θ, ν.real {θ} ≠ 0 ∧ ∀ r ∈ Icc (-1 : ℝ) 1, entry[ψ, r ^ d] = K θ r}) :
        Set C(Icc (-1 : ℝ) 1, ℝ))) (hα : 0 < α)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Θ → ℝ, Measurable v ∧ (∀ θ, 0 < v θ) ∧ (∀ θ, |v θ - 1| ≤ δ) ∧
      ∃ (p₀ : ℝ → ℝ) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)), IsMonotonePath 1 p₀ ∧
        ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
          randomPerceptronParisiValue ν f α ∧
        IsQuantilePath Γ.toMeasure (fun s => p₀ s ^ d) ∧ IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
        ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
          ∀ Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ),
            (∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) =>
              typedPatternLaw[ν, q.2]).bind fun x => Measure.infinitePi fun _ : ℕ =>
                typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]).map
                  fun σ l l' => overlap[q.2, σ l, σ l'] ^ d) →
            Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  -- the bound `η` for the change of the strengths
  let η : ℝ := min δ (1 / 2)
  have hη : 0 < η := lt_min hδ (by norm_num)
  have hηB : η / (B ^ 2 + 1) * B ^ 2 ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le
  obtain ⟨v, hvm, hv1, p₀, hp₀⟩ := hf.exists_strength_isSelectedMinimizer hu hB hK hα.le
    (δ := η / (B ^ 2 + 1)) (by positivity)
    (hηB.trans_lt ((min_le_right _ _).trans_lt (by norm_num)))
  have hv2 (θ : Θ) := (hv1 θ).trans hηB
  have hv0 (θ : Θ) : 0 < v θ := by
    linarith [(abs_le.1 ((hv2 θ).trans (min_le_right _ _))).1]
  have hvB (θ : Θ) : |v θ| ≤ 2 := abs_le.2 ⟨by linarith [hv0 θ], by
    linarith [(abs_le.1 ((hv2 θ).trans (min_le_right _ _))).2]⟩
  obtain ⟨Γ, hΓ, hq⟩ := IsMonotonePath.exists_isGhirlandaGuerraOverlapLaw
    (one_pow (M := ℝ) d ▸ hp₀.isMonotonePath.pow d)
  refine ⟨v, hvm, hv0, fun θ => (hv2 θ).trans (min_le_left _ _), p₀, Γ, hp₀.isMonotonePath,
    hp₀.add_isingEntropy_eq, hq, hΓ,
    fun M hM Λ hΛ => tendsto_overlapArray_pow_weak_patterns_of_dense_span
      (u := fun θ x => v θ * u θ x) (K := fun θ r => v θ ^ 2 * K θ r) (B := 2 * B) hf
      (fun θ => (hfu θ).imp_right fun h => by funext x; simp [h])
      ((hvm.comp measurable_fst).mul hu) (fun θ x => (abs_mul _ _).trans_le (mul_le_mul (hvB θ)
        (hB θ x) (abs_nonneg _) two_pos.le)) (fun θ r hr => ?_) ?_ hα hM hp₀ hΓ hq hΛ⟩
  · rw [← hK θ r hr, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  -- the overlap functions `v θ ^ 2 * K θ` have the same span
  refine hd.mono (Submodule.span_le.2 ?_)
  rintro ψ (rfl | ⟨θ, hθ, hψ⟩)
  · exact Submodule.subset_span (mem_insert _ _)
  refine (Submodule.smul_mem_iff _ (pow_ne_zero 2 (hv0 θ).ne')).1
    (Submodule.subset_span (.inr ⟨θ, hθ, fun r hr => ?_⟩))
  rw [smul_apply, smul_eq_mul, hψ r hr]

/-- **The law of all overlaps for almost equal strengths, without a hypothesis on the minimizers.**
Let `f` be an integrable activation, and let `u` be bounded weak functions with `f θ = 0` or
`u θ = 0` for every type. Suppose that the constant `1` and the overlap functions `K θ` of the types
of positive probability have a dense span in `C([-1, 1], ℝ)`. Then for each `δ > 0` there are
strengths `v > 0` with `|v - 1| ≤ δ` and a minimizer `p₀` of the variational problem for `f`, such
that the law of the overlaps for the activation functions `f θ + ε v θ u θ` converges to the law `Γ`
with the Ghirlanda–Guerra identities and the quantile path `p₀`. The strengths depend on `f`, `u`,
`α` and `δ`, but not on the sizes. If there are several minimizers, `p₀` can depend on the
strengths. -/
theorem exists_strength_tendsto_overlapArray_of_dense_span
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) |
      ∃ θ, ν.real {θ} ≠ 0 ∧ ∀ r, ψ r = K θ r}) : Set C(Icc (-1 : ℝ) 1, ℝ))) (hα : 0 < α)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Θ → ℝ, Measurable v ∧ (∀ θ, 0 < v θ) ∧ (∀ θ, |v θ - 1| ≤ δ) ∧
      ∃ (p₀ : ℝ → ℝ) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)),
        ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
          randomPerceptronParisiValue ν f α ∧
        IsQuantilePath Γ.toMeasure p₀ ∧ IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
        ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
          ∀ Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ),
            (∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) =>
              typedPatternLaw[ν, q.2]).bind fun x => Measure.infinitePi fun _ : ℕ =>
                typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]).map
                  fun σ l l' => overlap[q.2, σ l, σ l']) →
            Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  obtain ⟨v, hvm, hv0, hv1, p₀, Γ, -, h, hq, hΓ, hlim⟩ :=
    exists_strength_tendsto_overlapArray_pow_of_dense_span (d := 1) hf hfu hu hB hK
      (dense_span_overlapFunction_pow_one hd) hα hδ
  simp only [pow_one] at hq hlim
  exact ⟨v, hvm, hv0, hv1, p₀, Γ, h, hq, hΓ, hlim⟩

/-- **The law of the powers of all overlaps for random convex activation functions.** Let almost
every `f θ` be convex and Lipschitz with a square integrable Lipschitz constant. Let the bounded
weak functions `u` have overlap functions `K` with the dense span of
`tendsto_overlapArray_pow_weak_patterns_of_dense_span` for the exponent `d`. Then, for every density
`α > 0`, the law of the array of the powers `R(σˡ, σˡ') ^ d` converges to the law `Γ` with the
Ghirlanda–Guerra identities and the quantile path `p₀ ^ d`, where `p₀` is the minimizer of the
variational problem for `f`. There is no hypothesis on the minimizer. -/
theorem exists_tendsto_overlapArray_pow_of_convexOn_of_dense_span {L : Θ → ℝ≥0}
    (hf : IsIntegrableActivation ν f) (hL2 : Integrable (fun θ => (L θ : ℝ) ^ 2) ν)
    (hL : ∀ᵐ θ ∂ν, LipschitzWith (L θ) (f θ)) (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ))
    (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) |
      ∃ θ, ν.real {θ} ≠ 0 ∧ ∀ r ∈ Icc (-1 : ℝ) 1, entry[ψ, r ^ d] = K θ r}) :
        Set C(Icc (-1 : ℝ) 1, ℝ))) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]).bind
      fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l'] ^ d) :
    ∃ (p₀ : ℝ → ℝ) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)), IsMonotonePath 1 p₀ ∧
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
        randomPerceptronParisiValue ν f α ∧
      IsQuantilePath Γ.toMeasure (fun s => p₀ s ^ d) ∧ IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
      Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  obtain ⟨p₀, hp₀, h⟩ := hf.exists_isMonotonePath_eq_randomPerceptronParisiValue hα.le
  obtain ⟨Γ, hΓ, hq⟩ := IsMonotonePath.exists_isGhirlandaGuerraOverlapLaw
    (one_pow (M := ℝ) d ▸ hp₀.pow d)
  exact ⟨p₀, Γ, hp₀, h, hq, hΓ, tendsto_overlapArray_pow_weak_patterns_of_dense_span hf hfu hu hB hK
    hd hα hM (hf.isSelectedMinimizer_of_forall_ae_eq hα.le hp₀ fun p hp hpP =>
      hf.ae_eq_of_add_isingEntropy_eq_randomPerceptronParisiValue hL2 hL hconv hα.le hp hp₀ hpP h)
    hΓ hq hΛ⟩

/-- **The law of all overlaps for random convex activation functions.** Let almost every `f θ` be
convex and Lipschitz with a square integrable Lipschitz constant, and let the weak functions be the
functions `sin + cos` of `dense_span_overlapFunction_sin_add_cos`. Then, for every density `α > 0`,
the law of the array of overlaps converges to the law `Γ` with the Ghirlanda–Guerra identities such
that one overlap has the law of the minimizer `p₀` of the variational problem for `f`. In
particular, the limit is ultrametric. There is no hypothesis on the minimizer. -/
theorem exists_tendsto_overlapArray_of_convexOn {L : Θ → ℝ≥0}
    (hf : IsIntegrableActivation ν f) (hL2 : Integrable (fun θ => (L θ : ℝ) ^ 2) ν)
    (hL : ∀ᵐ θ ∂ν, LipschitzWith (L θ) (f θ)) (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ))
    (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B) {i : ℕ → Θ} {a : ℕ → ℝ}
    (hi : ∀ n, u (i n) = fun x => a n * (Real.sin (√(n + 1) * x) + Real.cos (√(n + 1) * x)))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]).bind
      fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l']) :
    ∃ (p₀ : ℝ → ℝ) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)),
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
        randomPerceptronParisiValue ν f α ∧
      IsQuantilePath Γ.toMeasure p₀ ∧ IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
      Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  obtain ⟨p₀, Γ, -, h, hq, hΓ, hlim⟩ := exists_tendsto_overlapArray_pow_of_convexOn_of_dense_span
    (d := 1) hf hL2 hL hconv hfu hu hB (fun _ _ _ => rfl)
    (dense_span_overlapFunction_pow_one (dense_span_overlapFunction_sin_add_cos hi ha hν)) hα hM
    (by simpa only [pow_one] using hΛ)
  exact ⟨p₀, Γ, h, by simpa only [pow_one] using hq, hΓ, hlim⟩

end SpinGlasses
