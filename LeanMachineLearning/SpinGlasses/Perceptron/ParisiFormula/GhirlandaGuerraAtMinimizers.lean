/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.GeometricPairing
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.PairLaw
import LeanMachineLearning.ForMathlib.Probability.Gibbs.AnnealedReplicaSymmetry
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeGhirlandaGuerra
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SynchronizedTreeOverlap
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.MeanContinuity
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.MomentCriterion
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EventuallyUniformOnCompact
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PiCoordinatewiseLipschitz
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullCascadeInvariance
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The joint Ghirlanda–Guerra identities at the minimizers (Lemma 5.5)

At each dimension `N`, `eventually_forall_isMinOn_abs_overlapArray_ghirlandaGuerra_defect_le`
(`FullCascadeVariance.lean`) bounds the joint Ghirlanda–Guerra defect of the overlap array `(R, T)`
at every minimizer of the comparison functional, for the exponent pairs that the perturbation
contains. This file lets `N → ∞`.

* `SpinGlasses.overlapArray_ae_mem_and_exchangeable` and
  `SpinGlasses.exchangeable_and_ae_posSemidef_of_tendsto_overlapArray`: at each `N` and in every
  weak limit, the law of the overlap arrays is exchangeable and carried by the arrays whose two
  components are positive semidefinite with unit diagonal;
* `SpinGlasses.abs_integral_poisson_gibbs_replica_sub_le_mul_dist` and
  `SpinGlasses.eventually_forall_comparisonBox_abs_cascade_treeOverlap_ge_sub_le`: Gibbs replica
  averages are Lipschitz on the comparison box with a constant independent of the leaves, so the
  truncated tree-overlap law (5.5) holds up to `ε` uniformly on the box for large leaf sets;
* `SpinGlasses.integral_overlapArray_treeOverlap_eq_sum` and
  `SpinGlasses.map_treeOverlap_eq_stepPath_of_tendsto`: the law of `T 0 1` at each `N`, and in the
  limit the step law of the cascade;
* `SpinGlasses.exists_ghirlandaGuerra_overlapArray_limit_of_isMinOn`: if every exponent pair is
  eventually perturbed under the penalty condition of `(5.12)`, and the defect bound at each pair
  tends to `0`, then every weak subsequential limit of the overlap-array laws at the minimizers
  satisfies the joint Ghirlanda–Guerra identities and the tree-overlap law (5.5), together with
  the exchangeability and the Gram structure of
  `exchangeable_and_ae_posSemidef_of_tendsto_overlapArray`;
* `SpinGlasses.exists_ghirlandaGuerra_overlapArray_limit_of_isMinOn_dyadic`: the same for the
  perturbation of the paper, `b_j = a_N 2^{-j}` and penalty weights `2^{-j}` for the `j`-th pair,
  `1 ≤ j ≤ N`, when the amplitude `a_N` and the step `s_N` satisfy `s_N → 0`, `a_N² / N → 0`,
  `N s_N / a_N² → 0` and `√N / (s_N a_N²) → 0`;
* `SpinGlasses.exists_isQuantilePath_integral_spin_mul_indicator_eq`: in such a limit, `R 0 1` has a
  quantile path `p`, and the tail identity behind (5.20) holds for `p`;
* `SpinGlasses.tendsto_rpow_perturbation_scaling`: these four limits hold for `a_N = √N N^{-γ}`
  and `s_N = N^{-β}` whenever `0 < γ`, `2γ < β` and `β + 2γ < 1/2`. The paper's choice
  `γ = 1/16`, `β = 1/4` gives a defect of order `N^{-1/8}`.

The paper's own route to Lemma 5.5, through (5.13)–(5.19), is not followed: the contact-point
theorem gives the defect at a fixed `N` directly from the second difference (5.16) and the
deviation bound of Lemma 5.2.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.2, (5.2), (5.5),
  (5.12) and Lemma 5.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r : ℕ}
  {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **The overlap arrays of the enriched model are exchangeable Gram arrays.** For `N ≠ 0`, let
`G ω` be a measurable family of probability measures on the configurations `(σ, γ)`, with disorder
`ω ~ P`. The law of the array of pairs `(R(σˡ, σˡ'), T(γˡ, γˡ'))` of an i.i.d. sample from `G ω`,
averaged over `ω`, is a probability measure, carried by the arrays whose two components are
positive semidefinite with unit diagonal, and invariant under every injective re-indexing. -/
theorem overlapArray_ae_mem_and_exchangeable {N : ℕ} (hN : N ≠ 0) {V : Type*} [DecidableEq V]
    {L : Finset (Fin r → V)} [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure ((Fin N → ℤˣ) × L)}
    [∀ ω, IsProbabilityMeasure (G ω)] (hG : Measurable G) {Λ : Measure (ℕ → ℕ → ℝ × ℝ)}
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      enrichedOverlapArray[N, r]) :
    IsProbabilityMeasure Λ ∧
      (∀ᵐ A ∂Λ, (Matrix.of fun l l' => (A l l').1).PosSemidef ∧
        (Matrix.of fun l l' => (A l l').2).PosSemidef ∧
        ∀ l, (A l l).1 ∈ ({1} : Set ℝ) ∧ (A l l).2 ∈ ({1} : Set ℝ)) ∧
      ∀ e : ℕ → ℕ, Injective e → Λ.map (fun A l l' => A (e l) (e l')) = Λ := by
  have hR := Matrix.posSemidef_of_const_mul_dotProduct
    (fun a : (Fin N → ℤˣ) × L => fun i => ((a.1 i : ℤ) : ℝ)) (inv_nonneg.2 (Nat.cast_nonneg N))
  have hT := Matrix.posSemidef_of_const_mul_dotProduct
    (fun a : (Fin N → ℤˣ) × L => treeGramVec a.2) zero_le_one
  simp only [one_mul, dotProduct_treeGramVec] at hT
  refine annealed_array hG (c := enrichedOverlap[N, r]) (measurable_of_finite _)
    ((isCompact_setOf_posSemidef_pair_diag_mem (fun _ => isCompact_singleton)
      fun _ => isCompact_singleton).isClosed.measurableSet) (fun σ => ⟨hR.submatrix σ,
        hT.submatrix σ, fun l =>
          ⟨inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hN) _, ?_⟩⟩) hΛ
  simp only [Set.mem_singleton_iff, Fin.prefixOverlap_self, Fin.val_last]
  exact div_self (by positivity)

/-- **Weak compactness of the overlap laws.** Every sequence of laws of overlap arrays with nonzero
numbers of spins has a weakly convergent subsequence. -/
theorem exists_strictMono_tendsto_overlapArray {N : ℕ → ℕ} (hN : ∀ k, N k ≠ 0) {V : ℕ → Type*}
    [∀ k, DecidableEq (V k)] {L : ∀ k, Finset (Fin r → V k)}
    [∀ k, MeasurableSpace ((Fin (N k) → ℤˣ) × L k)]
    [∀ k, MeasurableSingletonClass ((Fin (N k) → ℤˣ) × L k)] {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {G : ∀ k, Ω k → Measure ((Fin (N k) → ℤˣ) × L k)} [∀ k ω, IsProbabilityMeasure (G k ω)]
    (hG : ∀ k, Measurable (G k)) {μ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    (hμ : ∀ k, (μ k : Measure (ℕ → ℕ → ℝ × ℝ)) =
      ((P k).bind fun ω => Measure.infinitePi fun _ : ℕ => G k ω).map
        enrichedOverlapArray[N k, r]) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ Γ, Tendsto (fun k => μ (ψ k)) atTop (𝓝 Γ) := by
  have h k := (overlapArray_ae_mem_and_exchangeable (hN k) (hG k) (hμ k)).2
  obtain ⟨ψ, Γ, hψ, hΓ, -, -⟩ := exists_tendsto_exchangeable_arrays
    (isCompact_setOf_posSemidef_pair_diag_mem (T := ℕ) (fun _ => isCompact_singleton)
      fun _ => isCompact_singleton) μ (fun k => (h k).1) fun k e _ => (h k).2 e e.injective
  exact ⟨ψ, hψ, Γ, hΓ⟩

/-- The law of the overlap array of the model with truncated cascade weights is a probability
measure, for every number of spins. -/
theorem isProbabilityMeasure_cascadeOverlapLaw {N : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ρ : Measure 𝒳} [IsProbabilityMeasure ρ] {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) (m₀ : (Fin N → ℤˣ) → ℝ) {L : Finset (Fin r → ℕ)} [Nonempty L]
    (ζ : ℕ → ℝ) (t : ℝ)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) :
    IsProbabilityMeasure cascadeOverlapLaw[N, r, ρ, ζ; f, m₀, L, b; t, h, u] :=
  (Measure.isProbabilityMeasure_map_iff measurable_enrichedOverlapArray.aemeasurable).2
    (isProbabilityMeasure_bind (Measure.measurable_infinitePi_const
      (measurable_enrichedGibbs_uncurry hf (measurable_configWeight m₀ L) h b
        u)).aemeasurable (ae_of_all _ fun _ => inferInstance))

/-- **Limits of the overlap-array laws are exchangeable Gram laws.** Let `L N` be eventually
nonempty leaf sets and `x N` any parameters. Every weak limit `ν`, along a filter `l ≤ atTop`, of
the laws of the overlap arrays `(R, T)` of the enriched model averaged over the cascade and the
rest of the disorder, is invariant under the permutations of finitely many replicas and is carried
by the arrays whose two components are positive semidefinite with unit diagonal. -/
theorem exchangeable_and_ae_posSemidef_of_tendsto_overlapArray {ζ : ℕ → ℝ}
    {𝒳 : ℕ → Type*} [∀ N, MeasurableSpace (𝒳 N)] {ρ : ∀ N, Measure (𝒳 N)}
    [∀ N, IsProbabilityMeasure (ρ N)] {f : ∀ N, (Fin N → ℤˣ) → 𝒳 N → ℝ}
    (hf : ∀ N σ, Measurable (f N σ)) (m₀ : ∀ N, (Fin N → ℤˣ) → ℝ) (b : ℕ → ℕ × ℕ → ℝ)
    {m : ℕ → ℕ} (enum : ∀ N, Fin (m N) ↪ ℕ × ℕ)
    {L : ℕ → Finset (Fin r → ℕ)} (hL : ∀ᶠ N in atTop, (L N).Nonempty)
    (x : ∀ N, ℝ × (Fin (r + 1) → ℝ) × (Fin (m N) → ℝ))
    {μ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} (hμ : ∀ N, (μ N : Measure (ℕ → ℕ → ℝ × ℝ)) =
      cascadeOverlapLaw[N, r, ρ N, ζ; f N, m₀ N, L N, b N;
        (x N).1, (x N).2.1, extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ)])
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {ν : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    (hν : Tendsto μ l (𝓝 ν)) :
    (∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      (ν : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun B l l' => B (e l) (e l')) = ν) ∧
    (∀ᵐ B ∂(ν : Measure (ℕ → ℕ → ℝ × ℝ)), (Matrix.of fun l l' => (B l l').1).PosSemidef ∧
      (Matrix.of fun l l' => (B l l').2).PosSemidef) ∧
    ∀ᵐ B ∂(ν : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ l, B l l = (1, 1) := by
  have h := exchangeable_array_of_tendsto (isCompact_setOf_posSemidef_pair_diag_mem
    (B₁ := fun _ => {1}) (B₂ := fun _ => {1}) (fun _ => isCompact_singleton)
    fun _ => isCompact_singleton) hν
    (hl ((hL.and (eventually_ne_atTop 0)).mono fun N ⟨hne, hN⟩ => ?_))
  · exact ⟨fun e _ => h.2 e e.injective, h.1.mono fun B hB => ⟨hB.1, hB.2.1⟩,
      h.1.mono fun B hB l => Prod.ext (hB.2.2 l).1 (hB.2.2 l).2⟩
  have : Nonempty (L N) := hne.to_subtype
  obtain ⟨-, hae, hex⟩ := overlapArray_ae_mem_and_exchangeable hN
    (measurable_enrichedGibbs_uncurry (hf N) (measurable_configWeight (m₀ N) (L N)) (x N).2.1
      (b N) (extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ))) (hμ N)
  exact ⟨hae, fun e _ => hex e e.injective⟩

/-- **Gibbs averages of the enriched model are Lipschitz in `(h, u)`, uniformly in the leaves.**
For fixed leaf weights and pattern count, changing `(h₁, u₁)` to `(h₂, u₂)` changes the mean
Gibbs average of an observable `|Φ| ≤ M` of `n` replicas by at most
`n (2 n + 1) M (N δh + 2 K δu ∑ b²)`. The constant does not depend on the leaf set. -/
theorem abs_integral_gibbs_replica_sub_hu_le {N : ℕ} (hN : N ≠ 0) {V : Type*} [DecidableEq V]
    {L : Finset (Fin r → V)} [Nonempty L] [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) (w : (Fin N → ℤˣ) × L → ℝ) {h₁ h₂ : Fin (r + 1) → ℝ}
    (h₁0 : 0 ≤ h₁ 0)
    (hm₁ : Monotone h₁) (h₂0 : 0 ≤ h₂ 0) (hm₂ : Monotone h₂) {b u₁ u₂ : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu₁ : ∀ p, |u₁ p| ≤ K) (hu₂ : ∀ p, |u₂ p| ≤ K) {δh δu : ℝ}
    (hδh : ∀ i : Fin (r + 1), |h₁ i - h₂ i| ≤ δh) (hδu : ∀ p : ℕ × ℕ, |u₁ p - u₂ p| ≤ δu) (n : ℕ)
    {R : Type*} [Fintype R] {Φ : (R → (Fin N → ℤˣ) × L) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) :
    |∫ ω, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w, h₁, b, u₁, n, ω])
        ∂enrichedLaw[N, L, ρ] -
      ∫ ω, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w, h₂, b, u₂, n, ω])
        ∂enrichedLaw[N, L, ρ]| ≤
      Fintype.card R * (2 * Fintype.card R + 1) * M * (N * δh + 2 * K * δu * ∑' p, b p ^ 2) := by
  set PB := disorderLaw[N, L]
  set PX := patternSeqLaw[ρ]
  let X : (Fin (r + 1) → ℝ) → (ℕ × ℕ → ℝ) →
      (FieldDisorder N L × JointPerturbDisorder N L) → ((Fin N → ℤˣ) × L) → ℝ :=
    fun h u ω x => hierarchicalFieldVec h x ⬝ᵥ ω.1 +
      ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω.2 p
  obtain ⟨hG₁, h0₁, hcov₁, -⟩ :=
    hasGaussianLaw_enrichedField_add_perturb (L := L) hN h₁0 hm₁ hb hb0 hu₁
  obtain ⟨hG₂, h0₂, hcov₂, -⟩ :=
    hasGaussianLaw_enrichedField_add_perturb (L := L) hN h₂0 hm₂ hb hb0 hu₂
  have hcov : ∀ x y : (Fin N → ℤˣ) × L,
      |∫ ω, X h₁ u₁ ω x * X h₁ u₁ ω y ∂PB - ∫ ω, X h₂ u₂ ω x * X h₂ u₂ ω y ∂PB| ≤
        N * δh + 2 * K * δu * ∑' p, b p ^ 2 := fun x y => by
    rw [hcov₁ x y, hcov₂ x y]
    exact abs_enrichedCovariance_sub_le hb hu₁ hu₂ hδh hδu x y
  -- the Gibbs measure at a pattern realization `y`, with the constant shift removed
  have hshift : ∀ (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ) (ω : _) (y : ℕ → 𝒳),
      enrichedGibbs[N, f, w, h, b, u, n, (ω, y)] = Measure.count.tilted fun x =>
        X h u ω x + (Real.log (w x) +
          ∑ j ∈ Finset.range n, f x.1 (y j)) := fun h u ω y => by
    conv_rhs => rw [← Measure.tilted_add_const _ _ (-(N * h (Fin.last r) / 2))]
    congr 1
    funext x
    simp only [enrichedBaseEnergy, X]
    ring
  have hm : ∀ (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ) (x : (Fin N → ℤˣ) × L),
      Measurable fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳) =>
        enrichedBaseEnergy w h b u ω.1 x + ∑ j ∈ range n, f x.1 (ω.2 j) :=
    fun h u x => (measurable_enrichedEnergy_uncurry hf (Ω := Unit) (w := fun _ => w)
        (fun _ => measurable_const) h b u x).comp (f := fun ω => ((), (n, ω))) (by fun_prop)
  have hF : ∀ (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ), Integrable
      (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳) =>
        ∫ τ, Φ τ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w, h, b, u, n, ω])) (PB.prod PX) :=
    fun h u => .of_bound ((measurable_integral_pi_count_tilted (R := R) (hm h u)
      (Θ := fun _ => Φ) fun _ => measurable_const).aestronglyMeasurable) M
      (ae_of_all _ fun ω => by
        have hP : IsProbabilityMeasure (Measure.pi fun _ : R =>
            enrichedGibbs[N, f, w, h, b, u, n, ω]) := inferInstance
        refine (norm_integral_le_of_norm_le_const (C := M) (ae_of_all _ fun σ =>
          (Real.norm_eq_abs _).trans_le (hΦ σ))).trans_eq ?_
        rw [probReal_univ, mul_one])
  rw [integral_prod_symm _ (hF h₁ u₁), integral_prod_symm _ (hF h₂ u₂),
    ← integral_sub (hF h₁ u₁).integral_prod_right (hF h₂ u₂).integral_prod_right]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) (ae_of_all _ fun y => ?_)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))
  simp only [hshift]
  exact abs_integral_pi_count_tilted_sub_le_of_covariance (X := fun x ω => X h₂ u₂ ω x)
    (Y := fun x ω => X h₁ u₁ ω x) hG₂ hG₁ h0₂ h0₁ hcov _ hΦ

/-- **Mixed Gibbs averages of the enriched model are Lipschitz in `(t, h, u)`, uniformly in the
leaves.** Let the leaf weights `w ω_c` depend measurably on a parameter `ω_c` with law `P`, and
average the Gibbs average of an observable `|Φ| ≤ M` of the replicas over the disorder, over
`n ~ Po(N t)` patterns and over `ω_c`. Changing `(t₁, h₁, u₁)` to `(t₂, h₂, u₂)` changes this
average by at most `n (2 n + 1) M (N δh + 2 K δu ∑ b²) + 2 M N |t₁ - t₂|`, with `n` the number
of replicas. The constant does not depend on the leaf set nor on the weights. -/
theorem abs_integral_poisson_gibbs_replica_sub_le {N : ℕ} (hN : N ≠ 0) {V : Type*}
    [DecidableEq V] {L : Finset (Fin r → V)} [Nonempty L] [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : Ω → (Fin N → ℤˣ) × L → ℝ} (hw : ∀ x, Measurable fun ω => w ω x)
    {h₁ h₂ : Fin (r + 1) → ℝ} (h₁0 : 0 ≤ h₁ 0) (hm₁ : Monotone h₁) (h₂0 : 0 ≤ h₂ 0)
    (hm₂ : Monotone h₂) {b u₁ u₂ : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ}
    (hu₁ : ∀ p, |u₁ p| ≤ K) (hu₂ : ∀ p, |u₂ p| ≤ K) {δh δu : ℝ}
    (hδh : ∀ i : Fin (r + 1), |h₁ i - h₂ i| ≤ δh) (hδu : ∀ p : ℕ × ℕ, |u₁ p - u₂ p| ≤ δu)
    (t₁ t₂ : ℝ) {R : Type*} [Fintype R] {Φ : (R → (Fin N → ℤˣ) × L) → ℝ} {M : ℝ}
    (hΦ : ∀ σ, |Φ σ| ≤ M) :
    |∫ c, ∫ n : ℕ, ∫ ω, ∫ τ, Φ τ
          ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w c, h₁, b, u₁, n, ω])
        ∂enrichedLaw[N, L, ρ] ∂poissonMeasure (N * t₁).toNNReal ∂P -
      ∫ c, ∫ n : ℕ, ∫ ω, ∫ τ, Φ τ
          ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w c, h₂, b, u₂, n, ω])
        ∂enrichedLaw[N, L, ρ] ∂poissonMeasure (N * t₂).toNNReal ∂P| ≤
      Fintype.card R * (2 * Fintype.card R + 1) * M * (N * δh + 2 * K * δu * ∑' p, b p ^ 2) +
        2 * M * (N * |t₁ - t₂|) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΦ fun _ => Classical.arbitrary _)
  have hg : ∀ (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ) (n : ℕ), Measurable fun c =>
      ∫ ω, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w c, h, b, u, n, ω])
        ∂enrichedLaw[N, L, ρ] := fun h u n =>
    (measurable_integral_pi_count_tilted (R := R) (Θ := fun _ => Φ)
      (fun x => (measurable_enrichedEnergy_uncurry hf hw h b u x).comp
        (f := fun p : Ω × _ => (p.1, (n, p.2))) (by fun_prop))
      fun _ => measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  have hC : ∀ (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ) (c : Ω) (n : ℕ),
      ‖∫ ω, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w c, h, b, u, n, ω])
        ∂enrichedLaw[N, L, ρ]‖ ≤ M := fun h u c n =>
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le
      (abs_integral_pi_count_tilted_le _ hΦ))).trans_eq (by rw [probReal_univ, mul_one])
  have h := norm_integral_integral_poissonMeasure_sub_le (P := P) (hg h₁ u₁) (hg h₂ u₂)
    (hC h₁ u₁) (hC h₂ u₂) (fun c n => (Real.norm_eq_abs _).trans_le
      (abs_integral_gibbs_replica_sub_hu_le hN hf (w c) h₁0 hm₁ h₂0 hm₂ hb hb0 hu₁ hu₂ hδh hδu
        n hΦ)) (N * t₁).toNNReal (N * t₂).toNNReal
  rw [Real.norm_eq_abs] at h
  refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hM)) _)
  have hl := Real.lipschitzWith_toNNReal.dist_le_mul (N * t₁) (N * t₂)
  rw [NNReal.dist_eq, Real.dist_eq, ← mul_sub, abs_mul] at hl
  simpa using hl

/-- **Mixed Gibbs averages of the enriched model are Lipschitz on the comparison box, uniformly
in the leaves**: on `[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m`, with the free perturbation
coordinates `enum j` and the others at `3/2`, the Lipschitz constant (for the sup distance) is
`n (2 n + 1) M (N + 4 ∑ b²) + 2 M N`, for `n` replicas and an observable `|Φ| ≤ M`. -/
theorem abs_integral_poisson_gibbs_replica_sub_le_mul_dist {N : ℕ} (hN : N ≠ 0) {V : Type*}
    [DecidableEq V] {L : Finset (Fin r → V)} [Nonempty L] [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : Ω → (Fin N → ℤˣ) × L → ℝ} (hw : ∀ x, Measurable fun ω => w ω x)
    {b : ℕ × ℕ → ℝ}
    (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {α H : ℝ}
    {x y : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H])
    (hy : y ∈ comparisonBox[r, m, α, H]) {R : Type*} [Fintype R] {Φ : (R → (Fin N → ℤˣ) × L) → ℝ}
    {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) :
    |∫ c, ∫ n : ℕ, ∫ ω, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w c, x.2.1, b,
          extend enum x.2.2 fun _ => (3 / 2 : ℝ), n, ω])
        ∂enrichedLaw[N, L, ρ] ∂poissonMeasure (N * x.1).toNNReal ∂P -
      ∫ c, ∫ n : ℕ, ∫ ω, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w c, y.2.1, b,
          extend enum y.2.2 fun _ => (3 / 2 : ℝ), n, ω])
        ∂enrichedLaw[N, L, ρ] ∂poissonMeasure (N * y.1).toNNReal ∂P| ≤
      (Fintype.card R * (2 * Fintype.card R + 1) * M * (N + 4 * ∑' p, b p ^ 2) + 2 * M * N) *
        dist x y := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΦ fun _ => Classical.arbitrary _)
  have h := abs_integral_poisson_gibbs_replica_sub_le (ρ := ρ) (P := P) hN hf hw hx.2.1.1 hx.2.1.2.1
    hy.2.1.1 hy.2.1.2.1 hb hb0
    (abs_extend_perturbation_le_two enum fun j => hx.2.2 j (Set.mem_univ j))
    (abs_extend_perturbation_le_two enum fun j => hy.2.2 j (Set.mem_univ j))
    (δh := dist x.2.1 y.2.1)
    (fun i => (Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist _ _ i)) (δu := dist x.2.2 y.2.2)
    (fun p => (Real.dist_eq _ _).symm.le.trans (enum.injective.dist_extend_le _ _ _ p)) x.1 y.1
    hΦ
  have hd1 : |x.1 - y.1| ≤ dist x y := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist x.2.1 y.2.1 ≤ dist x y := by
    rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hd3 : dist x.2.2 y.2.2 ≤ dist x y := by
    rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hsq : 0 ≤ ∑' p, b p ^ 2 := tsum_nonneg fun p => sq_nonneg _
  refine h.trans ?_
  calc _ ≤ Fintype.card R * (2 * Fintype.card R + 1) * M *
          (N * dist x y + 2 * 2 * dist x y * ∑' p, b p ^ 2) + 2 * M * (N * dist x y) := by
        gcongr
    _ = _ := by ring

/-- **The tree-overlap law of the finite-leaf model converges uniformly on the comparison box**
(OpenAI, Eq. (5.5), up to the truncation, uniformly in the parameters): for every `ε > 0` and all
large enough finite leaf sets `L`, at every parameter of the box the expected Gibbs probability
that two replicas share at least `k` ancestors is within `ε` of `1` if `k = 0` and of
`1 - ζ (k - 1)` if `k ≥ 1`. The pointwise limit `tendsto_cascade_treeOverlap_ge` becomes uniform
because these probabilities are Lipschitz on the compact box with a constant independent of `L`
(`abs_integral_poisson_gibbs_replica_sub_le_mul_dist`). -/
theorem eventually_forall_comparisonBox_abs_cascade_treeOverlap_ge_sub_le {N : ℕ} (hN : N ≠ 0)
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {α H ε : ℝ} (hε : 0 < ε) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ x ∈ comparisonBox[r, m, α, H],
      |∫ u_c, ∫ n : ℕ, ∫ ω, ∫ τ : Fin 2 → (Fin N → ℤˣ) × L,
          (if k ≤ (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val).val then (1 : ℝ) else 0)
          ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs[N, f, configWeight[m₀, L, u_c], x.2.1,
            b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), n, ω])
          ∂enrichedLaw[N, L, ρ] ∂poissonMeasure (N * x.1).toNNReal ∂cascadeLaw(ζ) -
        (if k = 0 then 1 else 1 - ζ (k - 1))| ≤ ε := by
  set c : ℝ := if k = 0 then 1 else 1 - ζ (k - 1)
  set Q := fun (L : Finset (Fin r → ℕ)) (x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)) =>
    ∫ u_c, ∫ n : ℕ, ∫ ω, ∫ τ : Fin 2 → (Fin N → ℤˣ) × L,
      (if k ≤ (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val).val then (1 : ℝ) else 0)
      ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs[N, f, configWeight[m₀, L, u_c], x.2.1,
        b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), n, ω])
      ∂enrichedLaw[N, L, ρ] ∂poissonMeasure (N * x.1).toNNReal ∂cascadeLaw(ζ) with hQ
  have hunif := isCompact_comparisonBox.eventually_forall_le_add (half_pos hε) (l := atTop)
    (M := Fintype.card (Fin 2) * (2 * Fintype.card (Fin 2) + 1) * 1 * (N + 4 * ∑' p, b p ^ 2) +
      2 * 1 * N) (c := ε / 2) (F := fun L x => |Q L x - c|) (S := comparisonBox[r, m, α, H]) ?_
    fun x hx => (Metric.tendsto_nhds.1 (tendsto_cascade_treeOverlap_ge hN hζ0 hζ1 hmono hf hC hm₀
      hx.2.1.1 hx.2.1.2.1 hb hb0
      (abs_extend_perturbation_le_two enum fun j => hx.2.2 j (Set.mem_univ j)) x.1 k hk)
      (ε / 2) (half_pos hε)).mono fun L hL => (Real.dist_eq _ _ ▸ hL).le
  · filter_upwards [hunif] with L hL x hx
    linarith [hL x hx]
  · filter_upwards [eventually_finset_mem_atTop (fun _ => 0)] with L hL x hx y hy
    have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
    have h := abs_integral_poisson_gibbs_replica_sub_le_mul_dist (ρ := ρ) (P := cascadeLaw(ζ)) hN hf
      (measurable_configWeight m₀ L) hb hb0 enum hx hy (M := 1)
      (Φ := fun τ : Fin 2 → (Fin N → ℤˣ) × L =>
        if k ≤ (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val).val then (1 : ℝ) else 0)
      fun _ => by split_ifs <;> norm_num
    have h2 := abs_sub_abs_le_abs_sub (Q L x - c) (Q L y - c)
    rw [sub_sub_sub_cancel_right] at h2
    linarith

/-- Gibbs replica averages of the enriched model, averaged over the product of the law `P` of the
leaf weights and the joint law of the pattern count and the disorder, are iterated averages over
`P` and that joint law. -/
theorem integral_prod_enrichedGibbs_replica_eq_integral_integral {N : ℕ} {V : Type*}
    [DecidableEq V] {L : Finset (Fin r → V)} [Nonempty L] [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : Ω → (Fin N → ℤˣ) × L → ℝ} (hw : ∀ x, Measurable fun ω => w ω x)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (a : ℝ≥0) {R : Type*} [Fintype R]
    (Φ : (R → (Fin N → ℤˣ) × L) → ℝ) :
    ∫ q, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2])
        ∂(P.prod ((poissonMeasure a).prod enrichedLaw[N, L, ρ])) =
      ∫ c, ∫ d, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w c, h, b, u, d.1, d.2])
        ∂((poissonMeasure a).prod enrichedLaw[N, L, ρ]) ∂P := by
  have hm := measurable_integral_pi_count_tilted (R := R) (Θ := fun _ => Φ)
    (fun x => measurable_enrichedEnergy_uncurry hf hw h b u x) fun _ => measurable_const
  obtain ⟨M, hM⟩ := Finite.exists_le fun σ => |Φ σ|
  exact integral_prod _ (.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun q =>
    (Real.norm_eq_abs _).trans_le (abs_integral_pi_count_tilted_le _ hM)))

/-- Gibbs replica averages of the enriched model, averaged over the product of the law `P` of the
leaf weights, the Poisson law of the pattern count and the law of the disorder, are the iterated
averages. -/
theorem integral_prod_enrichedGibbs_replica_eq {N : ℕ} {V : Type*} [DecidableEq V]
    {L : Finset (Fin r → V)} [Nonempty L] [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : Ω → (Fin N → ℤˣ) × L → ℝ} (hw : ∀ x, Measurable fun ω => w ω x)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (a : ℝ≥0) {R : Type*} [Fintype R]
    (Φ : (R → (Fin N → ℤˣ) × L) → ℝ) :
    ∫ q, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2])
        ∂(P.prod ((poissonMeasure a).prod enrichedLaw[N, L, ρ])) =
      ∫ c, ∫ n : ℕ, ∫ ω, ∫ τ, Φ τ
          ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w c, h, b, u, n, ω])
        ∂enrichedLaw[N, L, ρ] ∂poissonMeasure a ∂P := by
  have hm := measurable_integral_pi_count_tilted (R := R) (Θ := fun _ => Φ)
    (fun x => measurable_enrichedEnergy_uncurry hf hw h b u x) fun _ => measurable_const
  obtain ⟨M, hM⟩ := Finite.exists_le fun σ => |Φ σ|
  rw [integral_prod_enrichedGibbs_replica_eq_integral_integral hf hw h b u a Φ]
  exact integral_congr_ae (ae_of_all _ fun c => integral_prod _
    (.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable M
      (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (abs_integral_pi_count_tilted_le _ hM))))

/-- **Two-replica averages under the overlap-array law at a fixed `N`.** Under the law `Λ` of the
overlap arrays of the enriched model, the mean of any measurable function `g` of the entry
`B 0 1` is the annealed Gibbs average of `g` at the overlaps of two replicas. -/
theorem integral_overlapArray_eq_integral_replica_pair {N : ℕ} {V : Type*} [DecidableEq V]
    {L : Finset (Fin r → V)} [Nonempty L] [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : Ω → (Fin N → ℤˣ) × L → ℝ} (hw : ∀ x, Measurable fun ω => w ω x)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (a : ℝ≥0)
    {Λ : Measure (ℕ → ℕ → ℝ × ℝ)} (hΛ : Λ = ((P.prod ((poissonMeasure a).prod
      enrichedLaw[N, L, ρ])).bind fun q => Measure.infinitePi fun _ : ℕ =>
        enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2]).map
      enrichedOverlapArray[N, r])
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    ∫ B, g (B 0 1) ∂Λ = ∫ q, ∫ τ : Fin 2 → (Fin N → ℤˣ) × L,
        g (enrichedOverlap[N, r] (τ 0) (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2])
        ∂(P.prod ((poissonMeasure a).prod enrichedLaw[N, L, ρ])) := by
  subst hΛ
  rw [integral_map (f := fun B : ℕ → ℕ → ℝ × ℝ => g (B 0 1))
    measurable_enrichedOverlapArray.aemeasurable (hg.comp (by fun_prop)).aestronglyMeasurable]
  exact Measure.integral_bind_infinitePi_count_tilted_comp
    (Measurable.of_eval fun x => measurable_enrichedEnergy_uncurry hf hw h b u x).aemeasurable
    Fin.val_injective (fun τ : Fin 2 → (Fin N → ℤˣ) × L => g (enrichedOverlap[N, r] (τ 0) (τ 1)))

/-- **The law of the tree overlap of two replicas at a fixed `N`**: under the law `Λ` of the overlap
arrays `(R, T)` of the enriched model, with the leaf weights `w ω_c` for `ω_c ~ P` and the pattern
count `n ~ Po(a)`, the entry `T 0 1` takes the value `(k + 1) / (r + 1)` with the probability
`Q k - Q (k + 1)`, where `Q k` is the mean Gibbs probability that two replicas share at least `k`
ancestors. -/
theorem integral_overlapArray_treeOverlap_eq_sum {N : ℕ} {V : Type*} [DecidableEq V]
    {L : Finset (Fin r → V)} [Nonempty L] [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : Ω → (Fin N → ℤˣ) × L → ℝ} (hw : ∀ x, Measurable fun ω => w ω x)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (a : ℝ≥0)
    {Λ : Measure (ℕ → ℕ → ℝ × ℝ)} (hΛ : Λ = ((P.prod ((poissonMeasure a).prod
      enrichedLaw[N, L, ρ])).bind fun q => Measure.infinitePi fun _ : ℕ =>
        enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2]).map
      enrichedOverlapArray[N, r])
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ B, φ (B 0 1).2 ∂Λ = ∑ k ∈ Finset.range (r + 1),
      (∫ c, ∫ n : ℕ, ∫ ω, ∫ τ : Fin 2 → (Fin N → ℤˣ) × L,
          (if k ≤ (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val : ℕ) then (1 : ℝ) else 0)
          ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs[N, f, w c, h, b, u, n, ω])
          ∂enrichedLaw[N, L, ρ] ∂poissonMeasure a ∂P -
        ∫ c, ∫ n : ℕ, ∫ ω, ∫ τ : Fin 2 → (Fin N → ℤˣ) × L,
          (if k + 1 ≤ (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val : ℕ) then (1 : ℝ) else 0)
          ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs[N, f, w c, h, b, u, n, ω])
          ∂enrichedLaw[N, L, ρ] ∂poissonMeasure a ∂P) * φ (((k : ℝ) + 1) / (r + 1)) := by
  subst hΛ
  rw [integral_map (f := fun B : ℕ → ℕ → ℝ × ℝ => φ (B 0 1).2)
    measurable_enrichedOverlapArray.aemeasurable
    (hφ.comp (measurable_snd.comp ((measurable_pi_apply 1).comp
      (measurable_pi_apply 0)))).aestronglyMeasurable]
  refine (Measure.integral_bind_infinitePi_count_tilted_pair_eq_sum
    (Measurable.of_eval fun x => measurable_enrichedEnergy_uncurry hf hw h b u x).aemeasurable
    (fun x y : (Fin N → ℤˣ) × L => Fin.prefixOverlap x.2.val y.2.val)
    (fun k => φ (((k : ℝ) + 1) / (r + 1)))).trans ?_
  simp only [integral_prod_enrichedGibbs_replica_eq hf hw h b u a]

/-- **The tree-overlap law (5.5) in the limit.** Let `L N` be eventually nonempty leaf sets and let
the parameters `(t N, h N, b N, u N)` be arbitrary. If the mean Gibbs probability that two replicas
of the model with the truncated cascade weights share at least `k` ancestors tends to `1` for
`k = 0` and to `1 - ζ (k - 1)` for `1 ≤ k ≤ r`, then in every weak limit `ν` of the laws of the
overlap arrays, the entry `T 0 1` has the law of the step path with the partition
`0, ζ 0, …, ζ (r - 1), 1` and the values `(i + 1) / (r + 1)`: the hypothesis `hT` of
`integral_spin_mul_indicator_tree_ge_eq_tail_integral`. -/
theorem map_treeOverlap_eq_stepPath_of_tendsto {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) {𝒳 : ℕ → Type*}
    [∀ N, MeasurableSpace (𝒳 N)] {ρ : ∀ N, Measure (𝒳 N)} [∀ N, IsProbabilityMeasure (ρ N)]
    {f : ∀ N, (Fin N → ℤˣ) → 𝒳 N → ℝ} (hf : ∀ N σ, Measurable (f N σ))
    {m₀ : ∀ N, (Fin N → ℤˣ) → ℝ} {L : ℕ → Finset (Fin r → ℕ)}
    (hL : ∀ᶠ N in atTop, (L N).Nonempty) (t : ℕ → ℝ) (h : ℕ → Fin (r + 1) → ℝ) (b u : ℕ → ℕ × ℕ → ℝ)
    {μ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} (hμ : ∀ N, (μ N : Measure (ℕ → ℕ → ℝ × ℝ)) =
      cascadeOverlapLaw[N, r, ρ N, ζ; f N, m₀ N, L N, b N; t N, h N, u N])
    (hQ : ∀ k ≤ r, Tendsto (fun N => ∫ u_c, ∫ n : ℕ, ∫ ω, ∫ τ : Fin 2 → (Fin N → ℤˣ) × L N,
        (if k ≤ (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val : ℕ) then (1 : ℝ) else 0)
        ∂(Measure.pi fun _ : Fin 2 =>
          enrichedGibbs[N, f N, configWeight[m₀ N, L N, u_c], h N, b N, u N, n, ω])
        ∂enrichedLaw[N, L N, ρ N] ∂poissonMeasure (N * t N).toNNReal ∂cascadeLaw(ζ))
      atTop (𝓝 (if k = 0 then 1 else 1 - ζ (k - 1))))
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {ν : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    (hν : Tendsto μ l (𝓝 ν)) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
      (stepPath (r + 1) cascadePartition[r, ζ] fun i => (i : ℝ) / (r + 1 : ℝ)) =
      (ν : Measure (ℕ → ℕ → ℝ × ℝ)).map fun B => (B 0 1).2 := by
  have hc := isStepPath_cascade (q := 0) hζ0 hζ1 hmono (monotoneOn_const) rfl
  have hstep := isStepPath_natCast_div hc.weight_zero hc.weight_last hc.strictMonoOn_weight
    (d := (r + 1 : ℝ)) (by positivity)
  set Q := fun (N k : ℕ) => ∫ u_c, ∫ n : ℕ, ∫ ω, ∫ τ : Fin 2 → (Fin N → ℤˣ) × L N,
    (if k ≤ (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val : ℕ) then (1 : ℝ) else 0)
    ∂(Measure.pi fun _ : Fin 2 =>
      enrichedGibbs[N, f N, configWeight[m₀ N, L N, u_c], h N, b N, u N, n, ω])
    ∂enrichedLaw[N, L N, ρ N] ∂poissonMeasure (N * t N).toNNReal ∂cascadeLaw(ζ) with hQdef
  have hQ' : ∀ k ≤ r + 1, Tendsto (fun N => Q N k) atTop
      (𝓝 (1 - cascadePartition[r, ζ] k)) := fun k hk => by
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · convert hQ k (by omega) using 2
      split_ifs <;> first | omega | simp_all
    · have h0 : ∀ N, Q N (r + 1) = 0 := fun N => by
        simp only [hQdef, show ∀ x y : Fin r → ℕ, ¬ r + 1 ≤ (Fin.prefixOverlap x y : ℕ) from
          fun x y => Nat.not_le.2 (Fin.prefixOverlap x y).isLt, ite_false, integral_zero]
      simp [h0]
  rw [hstep.map_stepPath]
  refine (ProbabilityMeasure.map_eq_sum_dirac_of_tendsto hν (T := fun B => (B 0 1).2)
    (by fun_prop) (w := fun N k => Q N k - Q N (k + 1))
    (w' := fun k => cascadePartition[r, ζ] (k + 1) - cascadePartition[r, ζ] k)
    (fun k hk => ?_) (fun k hk => ?_) (hl ?_)).symm
  · have hk' := Finset.mem_range.1 hk
    convert ((hQ' k (by omega)).sub (hQ' (k + 1) (by omega))).mono_left hl using 2
    ring
  · exact hstep.weight_sub_nonneg (Finset.mem_range.1 hk)
  · filter_upwards [hL] with N hne φ
    have : Nonempty (L N) := hne.to_subtype
    rw [hμ N, integral_overlapArray_treeOverlap_eq_sum (hf N)
      (measurable_configWeight (m₀ N) (L N)) (h N) (b N) (u N) _ rfl φ.continuous.measurable]
    push_cast
    rfl

/-- **The defect bound with the worst constants of the comparison box.** The bound of
`eventually_forall_isMinOn_abs_overlapArray_ghirlandaGuerra_defect_le` at a parameter
`x = (t, h, v)` of the box is at most its value for `t = α`, `h_r = H` and `v_j = 1`. -/
private theorem defect_bound_le_of_mem_comparisonBox {N m : ℕ} {α H s P B S D : ℝ} {C : ℝ}
    {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H]) (j : Fin m)
    (hs : 0 < s) (hP : 0 ≤ P) (hB : 0 < B) (hD : 0 ≤ D) :
    (Real.log 2 + 2 * N * P * s ^ 2 +
        3 * (√(N * x.2.1 (Fin.last r) + S + 2 * C ^ 2 * (N * x.1).toNNReal) + D)) /
          (s * x.2.2 j * B ^ 2) ≤
      (Real.log 2 + 2 * N * P * s ^ 2 +
        3 * (√(N * H + S + 2 * C ^ 2 * (N * α).toNNReal) + D)) / (s * B ^ 2) := by
  have h1 := hx.1.2
  have h2 := hx.2.1.2.2
  have hlog := Real.log_nonneg one_le_two
  refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hs.le (hx.2.2 j (Set.mem_univ _)).1)
    (sq_nonneg _)

/-- **The limit step of Lemma 5.5: the Ghirlanda–Guerra identities at the minimizers.** Let the data
of the comparison functional (the perturbation amplitudes `b N`, the penalties `pen N`, the list
`enum N` of perturbed exponent pairs) depend on `N`, and let `s N` be the step of the second
differences. Assume that every exponent pair `p ≠ (0, 0)` is eventually perturbed with the penalty
condition of `(5.12)`, and that the defect bound at `p`, with the worst constants of the comparison
box, tends to `0`. Then there are leaf sets `L N` such that, for any minimizers `x N` of the
comparison functionals, every weak subsequential limit of the laws of the overlap arrays `(R, T)`
under the perturbed Gibbs measures satisfies the joint Ghirlanda–Guerra identities, gives `T 0 1`
the law of the step path of the cascade (the paper's (5.5)), is exchangeable, and is carried by the
arrays whose two components are positive semidefinite with unit diagonal: these are the hypotheses
of the synchronization lemma `integral_spin_mul_indicator_tree_ge_eq_tail_integral`, apart from the
quantile path of `R 0 1`. The leaf sets are chosen so that, at each `N`, the truncated tree-overlap
law is within `1 / (N + 1)` of its limit uniformly on the box
(`eventually_forall_comparisonBox_abs_cascade_treeOverlap_ge_sub_le`). The theorem does not fix
the scaling: the
choice of the paper, `b_j = √N N^{-1/16} 2^{-j}`, `pen_j = 2^{-j}` and `s = N^{-1/4}`, gives a
defect of order `N^{-1/8}`. -/
theorem exists_ghirlandaGuerra_overlapArray_limit_of_isMinOn
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {𝒳 : ℕ → Type*} [∀ N, MeasurableSpace (𝒳 N)]
    {ρ : ∀ N, Measure (𝒳 N)} [∀ N, IsProbabilityMeasure (ρ N)] {f : ∀ N, (Fin N → ℤˣ) → 𝒳 N → ℝ}
    (hf : ∀ N σ, Measurable (f N σ)) {C : ℝ≥0} (hC : ∀ N σ y, |f N σ y| ≤ C)
    {m₀ : ∀ N, (Fin N → ℤˣ) → ℝ}
    (hm₀ : ∀ N, (∀ σ, 0 < m₀ N σ) ∧ ∑ σ, m₀ N σ = 1) {b : ℕ → ℕ × ℕ → ℝ}
    (hb : ∀ N, Summable (b N)) (hb0 : ∀ N p, 0 ≤ b N p) (q : ℕ → Fin (r + 1) → ℝ)
    (S_q V_q δ : ℕ → ℝ) {m : ℕ → ℕ} (enum : ∀ N, Fin (m N) ↪ ℕ × ℕ) {pen : ℕ → ℕ × ℕ → ℝ}
    (hpen : ∀ N p, 0 ≤ pen N p) {α H : ℝ} {s ε : ℕ → ℝ} (hε : ∀ N, 0 < ε N)
    (hpair : ∀ p : ℕ × ℕ, 0 < p.1 + p.2 → ∀ᶠ N in atTop, p ∈ Set.range (enum N) ∧
      0 < b N p ∧ 0 < pen N p ∧ 0 < s N ∧ s N ≤ 1 / 2 ∧
      2 * (∑' p, b N p ^ 2) / N ≤ pen N p * (1 / 2 - s N) ^ 2)
    (hrate : ∀ p : ℕ × ℕ, 0 < p.1 + p.2 → Tendsto (fun N : ℕ =>
      (Real.log 2 + 2 * N * pen N p * s N ^ 2 +
        3 * (√(N * H + 2 ^ 2 * ∑' p, b N p ^ 2 + 2 * (C : ℝ) ^ 2 * (N * α).toNNReal) +
          2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
            cascadeLaw(ζ)]) + ε N)) / (s N * b N p ^ 2)) atTop (𝓝 0)) :
    ∃ L : ℕ → Finset (Fin r → ℕ),
      (∀ N, (fun _ : Fin r => (0 : ℕ)) ∈ L N ∧
        (N ≠ 0 → ∫ u_c, -Real.log (∑ β ∈ L N, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) ≤ 1)) ∧
      ∀ x : ∀ N, ℝ × (Fin (r + 1) → ℝ) × (Fin (m N) → ℝ),
      (∀ N, x N ∈ comparisonBox[r, m N, α, H]) →
      (∀ N, IsMinOn (cascadeComparisonFunctional (ρ N) ζ (L N) (f N) (m₀ N) (b N) (q N) (S_q N)
        (V_q N) (δ N) (enum N) (pen N ∘ enum N)) comparisonBox[r, m N, α, H] (x N)) →
      ∀ μ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (∀ N, (μ N : Measure (ℕ → ℕ → ℝ × ℝ)) =
        cascadeOverlapLaw[N, r, ρ N, ζ; f N, m₀ N, L N, b N;
          (x N).1, (x N).2.1, extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ)]) →
      ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop → ∀ ν, Tendsto μ l (𝓝 ν) →
        IsGhirlandaGuerraPairLaw 1 1 (ν : Measure (ℕ → ℕ → ℝ × ℝ)) ∧
        (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
          (stepPath (r + 1) cascadePartition[r, ζ] fun i => (i : ℝ) / (r + 1 : ℝ)) =
          (ν : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun B => (B 0 1).2) := by
  have hex : ∀ N, ∃ L₀ : Finset (Fin r → ℕ), (fun _ : Fin r => 0) ∈ L₀ ∧
      (N ≠ 0 → (∫ u_c, -Real.log (∑ β ∈ L₀, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) ≤ 1) ∧
        _ ∧ _) :=
    fun N => by
    rcases eq_or_ne N 0 with rfl | hN
    · exact ⟨{fun _ => 0}, by simp, fun h => absurd rfl h⟩
    have hpen_ev : ∀ᶠ L : Finset (Fin r → ℕ) in atTop,
        ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) ≤ 1 :=
      (tendsto_integral_neg_log_sum_cascadeWeight hζ0 hζ1 hmono).eventually
        (eventually_le_nhds one_pos)
    obtain ⟨L₀, hL₀⟩ := ((eventually_finset_mem_atTop (fun _ => 0)).and (hpen_ev.and
      ((eventually_forall_isMinOn_abs_overlapArray_ghirlandaGuerra_defect_le (ρ := ρ N) hN hζ0
        hζ1 hmono (hf N) (hC N) (hm₀ N) (hb N) (hb0 N) (q N) (S_q N) (V_q N) (δ N) (enum N)
        (pen := pen N ∘ enum N) (fun _ => hpen N _) (hε N) (α := α) (H := H)).and
      ((eventually_all_finite (Set.finite_Iic r)).2 fun k hk =>
        eventually_forall_comparisonBox_abs_cascade_treeOverlap_ge_sub_le (ρ := ρ N) hN hζ0 hζ1
          hmono (hf N) (hC N) (hm₀ N) (hb N) (hb0 N) (enum N) (α := α) (H := H)
            (ε := 1 / ((N : ℝ) + 1))
            (by positivity) k hk)))).exists
    exact ⟨L₀, hL₀.1, fun _ => hL₀.2⟩
  choose L hL using hex
  have hne : ∀ᶠ N in atTop, (L N).Nonempty :=
    .of_forall fun N => ⟨_, (hL N).1⟩
  refine ⟨L, fun N => ⟨(hL N).1, fun hN => ((hL N).2 hN).1⟩, fun x hx hmin μ hμ l _ hl ν hν =>
    have ⟨hperm, hpsd, hdiag⟩ :=
      exchangeable_and_ae_posSemidef_of_tendsto_overlapArray hf m₀ b enum hne x hμ hl hν
    ⟨⟨?_, hperm, hpsd, hdiag⟩, map_treeOverlap_eq_stepPath_of_tendsto hζ0
      hζ1 hmono hf hne (fun N => (x N).1) (fun N => (x N).2.1) b
      (fun N => extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ)) hμ (fun k hk => ?_) hl hν⟩⟩
  swap
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_
      tendsto_one_div_add_atTop_nhds_zero_nat)
    filter_upwards [eventually_ne_atTop 0] with N hN
    rw [norm_norm]
    exact ((hL N).2 hN).2.2 k hk (x N) (hx N)
  refine ghirlandaGuerra_prod_of_tendsto hν (K := 1) (.of_forall fun N k k' _ => ?_)
    fun n k m₁ m₂ p₁ p₂ hp => ?_
  · rw [hμ N]
    exact ae_map_enrichedOverlapArray_mem_of_forall _ (P := {z | |z.1| ≤ 1 ∧ |z.2| ≤ 1})
      ((measurableSet_le (f := fun z : ℝ × ℝ => |z.1|) (by fun_prop) measurable_const).inter
        (measurableSet_le (f := fun z : ℝ × ℝ => |z.2|) (by fun_prop) measurable_const))
      abs_enrichedOverlap_le_one k k'
  · refine squeeze_zero_norm' (hl (((hpair (p₁, p₂) hp).and (eventually_ne_atTop 0)).mono
      fun N ⟨⟨⟨j, hj⟩, hbp, hpp, hs0, hs2, hB⟩, hN⟩ => ?_)) ((hrate (p₁, p₂) hp).mono_left hl)
    have h := ((hL N).2 hN).2.1 (x N) (hx N) (hmin N) j (hj ▸ hbp) (by simpa [hj] using hpp) (s N)
      hs0 hs2 (by simpa [hj] using hB) _ (hμ N) n k m₁ m₂
    rw [Function.comp_apply, hj] at h
    rw [add_assoc (√_)] at h ⊢
    exact h.trans (defect_bound_le_of_mem_comparisonBox (hx N) j hs0 (hpen N _) hbp
      (add_nonneg (by positivity) (hε N).le))

/-- **The paper's perturbation contains every pair, with an allowed step.** Let the `j`-th pair
`p = Nat.unpair j` carry the amplitude `b_N(p) = a_N 2^{-j}` for `1 ≤ j ≤ N` and `0` otherwise, and
the penalty weight `2^{-j}`. If `a_N² / N → 0` and `s_N → 0`, then for each pair `p ≠ (0, 0)` and
all large `N`, `p` is perturbed, `b_N(p) > 0`, `0 < s_N ≤ 1/2`, and the penalty condition
`2 ∑ b_N² / N ≤ 2^{-j} (1/2 - s_N)²` of `(5.12)` holds. -/
theorem eventually_dyadic_perturbation_conditions {a s : ℕ → ℝ} {b : ℕ → ℕ × ℕ → ℝ}
    (hb : ∀ N p, b N p =
      if Nat.pair p.1 p.2 ∈ Icc 1 N then a N * (1 / 2) ^ Nat.pair p.1 p.2 else 0)
    (ha0 : ∀ N, 0 ≤ a N) (hapos : ∀ᶠ N in atTop, 0 < a N) (hs0 : ∀ᶠ N in atTop, 0 < s N)
    (hs : Tendsto s atTop (𝓝 0)) (ha2 : Tendsto (fun N : ℕ => a N ^ 2 / N) atTop (𝓝 0))
    (enum : ∀ N, Fin N ↪ ℕ × ℕ) (henum : ∀ N (i : Fin N), enum N i = Nat.unpair (i + 1))
    {p : ℕ × ℕ} (hp : 0 < p.1 + p.2) :
    ∀ᶠ N in atTop, p ∈ Set.range (enum N) ∧ 0 < b N p ∧ 0 < (1 / 2 : ℝ) ^ Nat.pair p.1 p.2 ∧
      0 < s N ∧ s N ≤ 1 / 2 ∧
      2 * (∑' p, b N p ^ 2) / N ≤ (1 / 2 : ℝ) ^ Nat.pair p.1 p.2 * (1 / 2 - s N) ^ 2 := by
  have hj1 := Nat.one_le_pair hp
  filter_upwards [eventually_ge_atTop (Nat.pair p.1 p.2), hapos, hs0,
    hs.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    ha2.eventually (eventually_le_nhds
      (show (0 : ℝ) < 3 / 128 * (1 / 2) ^ Nat.pair p.1 p.2 by positivity))]
    with N hNj haN hsN hs4 ha2N
  refine ⟨⟨⟨Nat.pair p.1 p.2 - 1, by omega⟩, ?_⟩, ?_, by positivity, hsN, by linarith, ?_⟩
  · rw [henum]
    simp only [Nat.sub_add_cancel hj1, Nat.unpair_pair]
  · simp only [hb, mem_Icc, hj1, hNj, and_self, ↓reduceIte]
    positivity
  · have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    calc 2 * (∑' q, b N q ^ 2) / N
        ≤ 2 * (4 / 3 * a N ^ 2) / N := by
          gcongr
          exact (summable_and_tsum_sq_le_of_abs_le_pow_pair
            (abs_le_of_eq_ite_pow_pair (ha0 N) (hb N))).2
      _ = 8 / 3 * (a N ^ 2 / N) := by ring
      _ ≤ 8 / 3 * (3 / 128 * (1 / 2) ^ Nat.pair p.1 p.2) := by gcongr
      _ = (1 / 2) ^ Nat.pair p.1 p.2 * (1 / 4) ^ 2 := by ring
      _ ≤ (1 / 2) ^ Nat.pair p.1 p.2 * (1 / 2 - s N) ^ 2 := by
          gcongr
          linarith

/-- **The defect bound of Lemma 5.5 tends to `0`.** For the perturbation of
`eventually_dyadic_perturbation_conditions`, if `N s_N / a_N² → 0` and `√N / (s_N a_N²) → 0`, then
the bound `(log 2 + 2 N 2^{-j} s² + 3 (√(N H + 4 ∑ b² + 2 C² (N α)₊) + c₁ + c₂)) / (s b_N(p)²)`
tends to `0`: the numerator is `2 N 2^{-j} s² + O(√N)` and the denominator is `s a_N² 4^{-j}`. -/
theorem tendsto_dyadic_defect_bound {a s : ℕ → ℝ} {b : ℕ → ℕ × ℕ → ℝ}
    (hb : ∀ N p, b N p =
      if Nat.pair p.1 p.2 ∈ Icc 1 N then a N * (1 / 2) ^ Nat.pair p.1 p.2 else 0)
    (ha0 : ∀ N, 0 ≤ a N) (hapos : ∀ᶠ N in atTop, 0 < a N) (hs0 : ∀ᶠ N in atTop, 0 < s N)
    (ha2 : Tendsto (fun N : ℕ => a N ^ 2 / N) atTop (𝓝 0))
    (has : Tendsto (fun N : ℕ => N * s N / a N ^ 2) atTop (𝓝 0))
    (hsa : Tendsto (fun N : ℕ => √N / (s N * a N ^ 2)) atTop (𝓝 0))
    (H α : ℝ) (C : ℝ≥0) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {p : ℕ × ℕ}
    (hp : 0 < p.1 + p.2) :
    Tendsto (fun N : ℕ => (Real.log 2 + 2 * N * (1 / 2) ^ Nat.pair p.1 p.2 * s N ^ 2 +
      3 * (√(N * H + 2 ^ 2 * ∑' q, b N q ^ 2 + 2 * (C : ℝ) ^ 2 * (N * α).toNNReal) + c₁ + c₂)) /
        (s N * b N p ^ 2)) atTop (𝓝 0) := by
  have hj1 := Nat.one_le_pair hp
  set j := Nat.pair p.1 p.2
  set K := 3 * √(|H| + 6 + 2 * (C : ℝ) ^ 2 * |α|) + Real.log 2 + 3 * (c₁ + c₂)
  have hlim := ((has.const_mul (2 * (1 / 2 : ℝ) ^ j)).add (hsa.const_mul K)).const_mul
    ((4 : ℝ) ^ j)
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero' (hs0.mono fun N hsN => div_nonneg (add_nonneg (add_nonneg
    (Real.log_nonneg one_le_two) (by positivity)) (mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) hc₁) hc₂)))
    (mul_nonneg hsN.le (sq_nonneg _))) ?_ hlim
  filter_upwards [eventually_ge_atTop (max j 1), hapos, hs0,
    ha2.eventually (eventually_le_nhds one_pos)] with N hN haN hsN ha2N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
  have hbp : b N p = a N * (1 / 2) ^ j := by
    simp only [hb, mem_Icc, hj1, le_of_max_le_left hN, and_self, ↓reduceIte, j]
  have haN2 : a N ^ 2 ≤ N := (div_le_one (by positivity)).1 ha2N
  have hsq := (summable_and_tsum_sq_le_of_abs_le_pow_pair
    (abs_le_of_eq_ite_pow_pair (ha0 N) (hb N))).2
  have hroot : √(N * H + 2 ^ 2 * ∑' q, b N q ^ 2 + 2 * (C : ℝ) ^ 2 * (N * α).toNNReal) ≤
      √N * √(|H| + 6 + 2 * (C : ℝ) ^ 2 * |α|) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : N * H ≤ N * |H| := mul_le_mul_of_nonneg_left (le_abs_self H) (by positivity)
    have h2 : 2 * (C : ℝ) ^ 2 * (N * α).toNNReal ≤ 2 * (C : ℝ) ^ 2 * (N * |α|) :=
      mul_le_mul_of_nonneg_left (by
        rw [Real.coe_toNNReal']
        exact max_le (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
          (by positivity)) (by positivity)
    nlinarith
  have hsqrt : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 hN1
  have hnum : Real.log 2 + 2 * N * (1 / 2) ^ j * s N ^ 2 +
      3 * (√(N * H + 2 ^ 2 * ∑' q, b N q ^ 2 + 2 * (C : ℝ) ^ 2 * (N * α).toNNReal) + c₁ + c₂) ≤
      2 * N * (1 / 2) ^ j * s N ^ 2 + K * √N := by
    have := mul_le_mul_of_nonneg_left hsqrt
      (add_nonneg (Real.log_nonneg one_le_two) (by positivity : 0 ≤ 3 * (c₁ + c₂)))
    simp only [K]
    linear_combination this + 3 * hroot
  have hpow : ((1 / 2 : ℝ) ^ j) ^ 2 = ((4 : ℝ) ^ j)⁻¹ := by
    rw [← pow_mul, mul_comm, pow_mul, ← inv_pow]
    norm_num
  rw [hbp]
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
  rw [mul_pow, hpow]
  field_simp

/-- **Lemma 5.5 for the dyadic perturbation.** With the perturbation of the paper,
`b_j = a_N 2^{-j}` and penalty weights `2^{-j}` for the `j`-th exponent pair `Nat.unpair j`,
`1 ≤ j ≤ N`, and an amplitude `a_N` and a step `s_N` with `s_N → 0`, `a_N² / N → 0`,
`N s_N / a_N² → 0` and `√N / (s_N a_N²) → 0`, there are leaf sets `L_N` such that every weak
subsequential limit of the overlap-array laws at minimizers of the comparison functionals satisfies
the joint Ghirlanda–Guerra identities, gives `T 0 1` the step law (5.5), is exchangeable, and is
carried by the Gram arrays with unit diagonal. `tendsto_rpow_perturbation_scaling` checks the four
limits for the paper's `a_N = √N N^{-1/16}` and `s_N = N^{-1/4}`. -/
theorem exists_ghirlandaGuerra_overlapArray_limit_of_isMinOn_dyadic
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {𝒳 : ℕ → Type*} [∀ N, MeasurableSpace (𝒳 N)]
    {ρ : ∀ N, Measure (𝒳 N)} [∀ N, IsProbabilityMeasure (ρ N)] {f : ∀ N, (Fin N → ℤˣ) → 𝒳 N → ℝ}
    (hf : ∀ N σ, Measurable (f N σ)) {C : ℝ≥0} (hC : ∀ N σ y, |f N σ y| ≤ C)
    {m₀ : ∀ N, (Fin N → ℤˣ) → ℝ}
    (hm₀ : ∀ N, (∀ σ, 0 < m₀ N σ) ∧ ∑ σ, m₀ N σ = 1) {a s : ℕ → ℝ}
    {b : ℕ → ℕ × ℕ → ℝ}
    (hb : ∀ N p, b N p =
      if Nat.pair p.1 p.2 ∈ Icc 1 N then a N * (1 / 2) ^ Nat.pair p.1 p.2 else 0)
    {pen : ℕ → ℕ × ℕ → ℝ} (hpen : ∀ N p, pen N p = (1 / 2) ^ Nat.pair p.1 p.2)
    (enum : ∀ N, Fin N ↪ ℕ × ℕ) (henum : ∀ N (i : Fin N), enum N i = Nat.unpair (i + 1))
    (ha0 : ∀ N, 0 ≤ a N) (hapos : ∀ᶠ N in atTop, 0 < a N) (hs0 : ∀ᶠ N in atTop, 0 < s N)
    (hs : Tendsto s atTop (𝓝 0)) (ha2 : Tendsto (fun N : ℕ => a N ^ 2 / N) atTop (𝓝 0))
    (has : Tendsto (fun N : ℕ => N * s N / a N ^ 2) atTop (𝓝 0))
    (hsa : Tendsto (fun N : ℕ => √N / (s N * a N ^ 2)) atTop (𝓝 0))
    (q : ℕ → Fin (r + 1) → ℝ) (S_q V_q δ : ℕ → ℝ) (α H : ℝ) :
    ∃ L : ℕ → Finset (Fin r → ℕ),
      (∀ N, (fun _ : Fin r => (0 : ℕ)) ∈ L N ∧
        (N ≠ 0 → ∫ u_c, -Real.log (∑ β ∈ L N, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) ≤ 1)) ∧
      ∀ x : ∀ N, ℝ × (Fin (r + 1) → ℝ) × (Fin N → ℝ),
      (∀ N, x N ∈ comparisonBox[r, N, α, H]) →
      (∀ N, IsMinOn (cascadeComparisonFunctional (ρ N) ζ (L N) (f N) (m₀ N) (b N) (q N) (S_q N)
        (V_q N) (δ N) (enum N) (pen N ∘ enum N)) comparisonBox[r, N, α, H] (x N)) →
      ∀ μ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (∀ N, (μ N : Measure (ℕ → ℕ → ℝ × ℝ)) =
        cascadeOverlapLaw[N, r, ρ N, ζ; f N, m₀ N, L N, b N;
          (x N).1, (x N).2.1, extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ)]) →
      ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop → ∀ ν, Tendsto μ l (𝓝 ν) →
        IsGhirlandaGuerraPairLaw 1 1 (ν : Measure (ℕ → ℕ → ℝ × ℝ)) ∧
        (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
          (stepPath (r + 1) cascadePartition[r, ζ] fun i => (i : ℝ) / (r + 1 : ℝ)) =
          (ν : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun B => (B 0 1).2) := by
  have hpen' : pen = fun _ p => (1 / 2 : ℝ) ^ Nat.pair p.1 p.2 := funext₂ hpen
  subst hpen'
  exact exists_ghirlandaGuerra_overlapArray_limit_of_isMinOn hζ0 hζ1 hmono hf hC hm₀
    (fun N => (summable_and_tsum_sq_le_of_abs_le_pow_pair
      (abs_le_of_eq_ite_pow_pair (ha0 N) (hb N))).1)
    (fun N p => by rw [hb]; split_ifs <;> [have := ha0 N; skip] <;> positivity)
    q S_q V_q δ enum (fun _ _ => by positivity) (ε := fun _ => 1) (fun _ => one_pos)
    (fun p hp => eventually_dyadic_perturbation_conditions hb ha0 hapos hs0 hs ha2 enum henum hp)
    (fun p hp => tendsto_dyadic_defect_bound hb ha0 hapos hs0 ha2 has hsa H α C
      (by positivity) zero_le_one hp)

/-- **Power scalings of the perturbation.** For `a_N = √N N^{-γ}` and `s_N = N^{-β}` with `0 < γ`,
`2γ < β` and `β + 2γ < 1/2`, the step tends to `0` and so do `a_N² / N = N^{-2γ}`,
`N s_N / a_N² = N^{2γ - β}` and `√N / (s_N a_N²) = N^{β + 2γ - 1/2}`. The paper takes `γ = 1/16`
(its `e_N = N^{-1/16}`) and `β = 1/4`. -/
theorem tendsto_rpow_perturbation_scaling {γ β : ℝ} (hγ : 0 < γ) (hγβ : 2 * γ < β)
    (hβ : β + 2 * γ < 1 / 2) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-β)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (√N * (N : ℝ) ^ (-γ)) ^ 2 / N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => N * (N : ℝ) ^ (-β) / (√N * (N : ℝ) ^ (-γ)) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => √N / ((N : ℝ) ^ (-β) * (√N * (N : ℝ) ^ (-γ)) ^ 2)) atTop (𝓝 0) := by
  have hpow : ∀ c : ℝ, 0 < c → Tendsto (fun N : ℕ => (N : ℝ) ^ (-c)) atTop (𝓝 0) := fun c hc =>
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  have ha : ∀ x : ℝ, 0 < x → (√x * x ^ (-γ)) ^ 2 = x ^ (1 - 2 * γ) := fun x hx => by
    rw [mul_pow, Real.sq_sqrt hx.le, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
    norm_num [mul_comm]
  have hev : ∀ (g : ℝ → ℝ) (c : ℝ), 0 < c → (∀ x : ℝ, 0 < x → g x = x ^ (-c)) →
      Tendsto (fun N : ℕ => g N) atTop (𝓝 0) := fun g c hc hg =>
    (hpow c hc).congr' ((eventually_gt_atTop 0).mono fun N hN => (hg N (by exact_mod_cast hN)).symm)
  refine ⟨hpow β (by linarith),
    hev (fun x => (√x * x ^ (-γ)) ^ 2 / x) (2 * γ) (by linarith) fun x hx => ?_,
    hev (fun x => x * x ^ (-β) / (√x * x ^ (-γ)) ^ 2) (β - 2 * γ) (by linarith) fun x hx => ?_,
    hev (fun x => √x / (x ^ (-β) * (√x * x ^ (-γ)) ^ 2)) (1 / 2 - β - 2 * γ) (by linarith)
      fun x hx => ?_⟩
  · rw [ha x hx, ← Real.rpow_sub_one hx.ne']
    ring_nf
  · rw [ha x hx, ← Real.rpow_one_add' hx.le (by linarith), ← Real.rpow_sub hx]
    ring_nf
  · rw [ha x hx, ← Real.rpow_add hx, Real.sqrt_eq_rpow, ← Real.rpow_sub hx]
    ring_nf

/-- **The tail identity behind (5.20) in a limit of Lemma 5.5.** Let `ν` have the properties that
`exists_ghirlandaGuerra_overlapArray_limit_of_isMinOn` gives: the joint Ghirlanda–Guerra
identities with exchangeability and Gram structure with unit diagonal, and the step law (5.5) of
`T 0 1`.
Then the spin overlap `R 0 1` has a quantile path `p`, and for every `j ≤ r + 1`,
`∫ R 0 1 · 1{T 0 1 ≥ (j + 1) / (r + 1)} dν = ∫_{ζ_{j-1}}^1 p` (with `ζ_{-1} = 0`, `ζ_r = 1`). -/
theorem exists_isQuantilePath_integral_spin_mul_indicator_eq {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {ν : Measure (ℕ → ℕ → ℝ × ℝ)} [IsProbabilityMeasure ν]
    (hν : IsGhirlandaGuerraPairLaw 1 1 ν)
    (hT : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
      (stepPath (r + 1) cascadePartition[r, ζ] fun i => (i : ℝ) / (r + 1 : ℝ)) =
      ν.map fun B => (B 0 1).2) :
    ∃ p, IsQuantilePath (ν.map fun B l l' => (B l l').1) p ∧ ∀ j ≤ r + 1,
      ∫ B, (B 0 1).1 * (if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂ν =
        ∫ u in cascadePartition[r, ζ] j..1, p u := by
  have : IsProbabilityMeasure (ν.map fun B l l' => (B l l').1) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance
  obtain ⟨p, hp⟩ := exists_isQuantilePath hν.map_fst
  have hc := isStepPath_cascade (q := 0) hζ0 hζ1 hmono monotoneOn_const rfl
  exact ⟨p, hp, fun j hj => integral_spin_mul_indicator_tree_ge_eq_tail_integral hc.weight_zero
    hc.weight_last hc.strictMonoOn_weight hν.ghirlandaGuerra hν.map_perm hν.ae_posSemidef
    (hν.ae_diag_eq.mono fun B h => by simp [h 0]) hp hT j hj⟩

end SpinGlasses
