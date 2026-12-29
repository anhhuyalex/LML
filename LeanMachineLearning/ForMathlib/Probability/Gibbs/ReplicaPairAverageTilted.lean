/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import Mathlib.Probability.Moments.Variance

/-!
# The pair average of Gibbs measures as a combination of pair terms

`integral_replicaPairAverage_eq_combination` expands the environment average of
`replicaPairAverage` into the combination `∑_{r<r'} T(r, r') - n ∑_r T(r, ∗₁) + n(n+1)/2 T(∗₁, ∗₂)`
of the pair terms `T(i, j) = 𝔼 ∫ F(τ ∘ some ∘ some) U(τ i, τ j)`, under integrability side
conditions.  For Gibbs measures `μ.tilted (E ω)` with a bounded measurable observable and a
bounded jointly measurable kernel these conditions hold automatically.

* `integral_replicaPairAverage_tilted_eq_combination`: the expansion for tilted measures.
* `integral_replicaPairAverage_tilted_finset_sum`: the expected pair average is additive over a
  finite family of kernels.
* `mul_integral_replicaPairAverage_tilted_sub_mul_eq_combination`: the expansion of a difference
  of pair averages of two systems.
* `abs_integral_replicaPairAverage_tilted_sub_const_mul_le`: a bound of the pair terms of `U - c V`
  gives a bound of the pair averages.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

variable {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [LinearOrder R]
  {μ : Measure α}

/-- **Expected pair averages of a finite sum of kernels.** For Gibbs measures `μ.tilted (E ω)`, a
bounded measurable observable and uniformly bounded, jointly measurable kernels, the expected pair
average of the sum of the kernels is the sum of the expected pair averages. -/
theorem integral_replicaPairAverage_tilted_finset_sum [IsFiniteMeasure μ] {ι : Type*}
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2) {P : Measure Ω} [IsFiniteMeasure P]
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) (s : Finset ι)
    {U : ι → Ω → α → α → ℝ}
    (hU : ∀ k ∈ s, Measurable fun p : Ω × (α × α) => U k p.1 p.2.1 p.2.2) {K : ℝ}
    (hUb : ∀ k ∈ s, ∀ ω a b, |U k ω a b| ≤ K) :
    ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (fun a b => ∑ k ∈ s, U k ω a b) ∂P =
      ∑ k ∈ s, ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (U k ω) ∂P := by
  rw [← integral_finsetSum _ fun k hk =>
    integrable_replicaPairAverage_tilted_of_bound hE (hU k hk) (hUb k hk) hF hFb]
  exact integral_congr_ae (ae_of_all _ fun ω => replicaPairAverage_finset_sum _ hF hFb s
    (fun k hk => (hU k hk).comp measurable_prodMk_left) fun k hk => hUb k hk ω)

/-- **Pair average of Gibbs measures, expanded.** For jointly measurable energy `E`
(the Gibbs laws `μ.tilted (E ω)` are zero or probability measures), a measurable bounded
observable `F` of `R` replicas, a jointly measurable bounded kernel `U` and a finite law `P` of
the environment, the environment
average of `replicaPairAverage` is the `replicaPairCombination` of the pair terms
`T i j = 𝔼 ∫ F (fun r => τ (some (some r))) * U ω (τ i) (τ j)`. -/
theorem integral_replicaPairAverage_tilted_eq_combination {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    [IsFiniteMeasure μ]
    {P : Measure Ω} [IsFiniteMeasure P] {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) {U : Ω → α → α → ℝ}
    (hU : Measurable fun p : Ω × (α × α) => U p.1 p.2.1 p.2.2) {K : ℝ}
    (hK : ∀ ω a b, |U ω a b| ≤ K) :
    ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (U ω) ∂P =
      replicaPairCombination (fun i j => ∫ ω, ∫ τ : Option (Option R) → α,
        F (fun r => τ (some (some r))) * U ω (τ i) (τ j)
          ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P) id := by
  have hmeas (i j : Option (Option R)) :
      Measurable fun p : Ω × (Option (Option R) → α) =>
        F (fun r => p.2 (some (some r))) * U p.1 (p.2 i) (p.2 j) := by
    have h1 : Measurable fun p : Ω × (Option (Option R) → α) =>
        F (fun r => p.2 (some (some r))) :=
      hF.comp (measurable_pi_iff.2 fun r =>
        (measurable_pi_apply (some (some r))).comp measurable_snd)
    have h2 : Measurable fun p : Ω × (Option (Option R) → α) => (p.1, (p.2 i, p.2 j)) :=
      measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
    exact h1.mul (hU.comp h2)
  have hbd (i j : Option (Option R)) (ω : Ω) (τ : Option (Option R) → α) :
      |F (fun r => τ (some (some r))) * U ω (τ i) (τ j)| ≤ C * K :=
    abs_mul_le_mul_of_abs_le (hFb _) (hK _ _ _)
  exact integral_replicaPairAverage_eq_combination P (fun ω => μ.tilted (E ω)) F U
    (fun i j ω => Integrable.of_bound
      ((hmeas i j).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (C * K)
      (Filter.Eventually.of_forall fun τ => by simpa using hbd i j ω τ))
    (fun i j => integrable_integral_pi_tilted hE (hmeas i j) (hbd i j))

/-- **A difference of pair averages of two systems, expanded.** For two Gibbs systems with the same
replicas, `a` times the pair average of the first minus `c` times the pair average of the second is
the pair combination of the differences `a T₁(i, j) - c T₂(i, j)` of the pair terms. -/
theorem mul_integral_replicaPairAverage_tilted_sub_mul_eq_combination [IsFiniteMeasure μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2) {P : Measure Ω}
    [IsFiniteMeasure P] {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    {U : Ω → α → α → ℝ} (hU : Measurable fun p : Ω × (α × α) => U p.1 p.2.1 p.2.2) {K : ℝ}
    (hK : ∀ ω a b, |U ω a b| ≤ K)
    {Ω' β : Type*} [MeasurableSpace Ω'] [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]
    {E' : Ω' → β → ℝ} (hE' : Measurable fun p : Ω' × β => E' p.1 p.2) {Q : Measure Ω'}
    [IsFiniteMeasure Q] {G : (R → β) → ℝ} (hG : Measurable G) {C' : ℝ} (hGb : ∀ σ, |G σ| ≤ C')
    {V : Ω' → β → β → ℝ} (hV : Measurable fun p : Ω' × (β × β) => V p.1 p.2.1 p.2.2) {L : ℝ}
    (hL : ∀ ω a b, |V ω a b| ≤ L) (a c : ℝ) {T : Option (Option R) → Option (Option R) → ℝ}
    (hT : ∀ i j, T i j =
      a * (∫ ω, ∫ τ : Option (Option R) → α, F (fun r => τ (some (some r))) * U ω (τ i) (τ j)
          ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P) -
        c * ∫ ω, ∫ τ : Option (Option R) → β, G (fun r => τ (some (some r))) * V ω (τ i) (τ j)
          ∂(Measure.pi fun _ => ν.tilted (E' ω)) ∂Q) :
    a * (∫ ω, replicaPairAverage (μ.tilted (E ω)) F (U ω) ∂P) -
        c * ∫ ω, replicaPairAverage (ν.tilted (E' ω)) G (V ω) ∂Q =
      (∑ p : R × R with p.1 < p.2, T (some (some p.1)) (some (some p.2))) -
        (Fintype.card R : ℝ) * (∑ r : R, T (some (some r)) (some none)) +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) / 2 * T (some none) none := by
  rw [integral_replicaPairAverage_tilted_eq_combination hE hF hFb hU hK,
    integral_replicaPairAverage_tilted_eq_combination hE' hG hGb hV hL]
  simp only [replicaPairCombination_eq, id, hT, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **Comparison of two pair averages.** If each pair term of the kernel `U` differs from `c` times
the pair term of the kernel `V` by at most `b`, then the pair averages differ by at most
`2 |R|² b`. -/
theorem abs_integral_replicaPairAverage_tilted_sub_const_mul_le {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) [IsFiniteMeasure μ]
    {P : Measure Ω} [IsFiniteMeasure P] {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) {U V : Ω → α → α → ℝ}
    (hU : Measurable fun p : Ω × (α × α) => U p.1 p.2.1 p.2.2) {K : ℝ}
    (hK : ∀ ω a b, |U ω a b| ≤ K)
    (hV : Measurable fun p : Ω × (α × α) => V p.1 p.2.1 p.2.2) {L : ℝ}
    (hL : ∀ ω a b, |V ω a b| ≤ L) (c : ℝ) {b : ℝ}
    (h : ∀ i j : Option (Option R), i ≠ j →
      |(∫ ω, ∫ τ : Option (Option R) → α, F (fun r => τ (some (some r))) * U ω (τ i) (τ j)
          ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P) -
        c * ∫ ω, ∫ τ : Option (Option R) → α, F (fun r => τ (some (some r))) * V ω (τ i) (τ j)
          ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P| ≤ b) :
    |(∫ ω, replicaPairAverage (μ.tilted (E ω)) F (U ω) ∂P) -
        c * ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (V ω) ∂P| ≤
      2 * (Fintype.card R : ℝ) ^ 2 * b := by
  rw [← one_mul (∫ ω, replicaPairAverage (μ.tilted (E ω)) F (U ω) ∂P),
    mul_integral_replicaPairAverage_tilted_sub_mul_eq_combination hE hF hFb hU hK hE hF hFb hV hL
      1 c fun i j => by rw [one_mul]]
  exact abs_replicaPairCombination_scalar_le _ h

end MeasureTheory
