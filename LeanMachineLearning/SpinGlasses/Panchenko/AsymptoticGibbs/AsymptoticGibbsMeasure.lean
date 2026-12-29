/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Exchangeable.AsymptoticGibbsMeasure
import LeanMachineLearning.SpinGlasses.Panchenko.AsymptoticGibbs.OverlapExchangeability
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
import TauCeti.Analysis.Matrix.Elliptope

/-!
# The asymptotic Gibbs measure of the SK model (Panchenko §1.3 and §1.5)

By `SpinGlasses.sk_annealed_gram_array` the annealed law `Λ_N` of the overlap array of the Gibbs
measure `G_N` is exchangeable and is carried by the positive semidefinite arrays with diagonal `1`,
which form a compact set.  Hence `Λ_N` converges weakly along a subsequence, and the limit has the
same two properties.  By the **Dovbysh–Sudakov representation theorem** (Thm 1.7 of the book) the
limit is the law of the array `(σˡ ⬝ σˡ')_{l ≠ l'}` of an i.i.d. sample from a random probability
measure `G` on the unit ball of a separable Hilbert space; `G` is the *asymptotic Gibbs measure*.

None of these steps uses the SK Hamiltonian.  They are carried out for an arbitrary sequence of
random measures in `ForMathlib/Probability/Exchangeable/AsymptoticGibbsMeasure.lean`; this file only
states the result for the SK model.

## Main declarations

* `SpinGlasses.exists_sk_asymptotic_overlap_law`: the annealed overlap laws `𝔼 G_N^{⊗∞}` of the SK
  model have a subsequence that converges weakly to an exchangeable law on positive semidefinite
  arrays with diagonal `1` (from `ProbabilityTheory.exists_tendsto_exchangeable_arrays`).
* `SpinGlasses.exists_sk_asymptotic_gibbs_measure`: the asymptotic Gibbs measure of the SK model
  (from `ProbabilityTheory.exists_asymptotic_gibbs_measure`).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.3, Eq. (1.75), and §1.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix BoundedContinuousFunction

namespace SpinGlasses

/-- The energy `β H_N` of the SK model is measurable in the disorder. -/
private lemma measurable_sk_energy {N : ℕ} (β : ℝ) (H : (Fin N → Fin N → ℝ) → (Fin N → ℤˣ) → ℝ)
    (hH : ∀ G σ, H G σ = (Real.sqrt N)⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ))))
    (σ : Fin N → ℤˣ) : Measurable fun G => β * H G σ := by
  have hc : Continuous fun G : Fin N → Fin N → ℝ => β * H G σ := by
    simp only [hH, dotProduct, Matrix.mulVec]
    fun_prop
  exact hc.measurable

/-- **The asymptotic overlap law of the SK model** (Panchenko §1.3). Let `Λ_N` be the annealed law
`𝔼 G_N^{⊗∞}` of the overlap array `(N⁻¹ σˡ ⬝ σˡ')` of i.i.d. replicas from the Gibbs measure `G_N`
of `H_N` (`Measure.count.tilted (β H_N)`), the disorder `G` being a standard Gaussian matrix. Then
along a subsequence `N_k + 1`, `Λ_{N_k + 1}` converges weakly to a probability measure `μ` on arrays
which is concentrated on positive semidefinite arrays with diagonal `1` (these are symmetric and
have entries in `[-1, 1]`) and exchangeable. By the Dovbysh–Sudakov theorem, `μ` is the law of the
Gram array of an i.i.d. sample from the *asymptotic Gibbs measure*. -/
theorem exists_sk_asymptotic_overlap_law {β : ℝ}
    (H : ∀ N : ℕ, (Fin N → Fin N → ℝ) → (Fin N → ℤˣ) → ℝ)
    (hH : ∀ N G σ, H N G σ = (Real.sqrt N)⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ))))
    (R : ∀ N : ℕ, (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ)
    (hR : ∀ N σ τ, R N σ τ = (N : ℝ)⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)))
    (Λ : ℕ → Measure (ℕ → ℕ → ℝ))
    (hΛ : ∀ N, 0 < N → Λ N =
      ((Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1).bind fun G =>
        Measure.infinitePi fun _ : ℕ =>
          (Measure.count : Measure (Fin N → ℤˣ)).tilted fun σ => β * H N G σ).map
        fun σ l l' => R N (σ l) (σ l')) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (ℕ → ℕ → ℝ)), StrictMono φ ∧ IsProbabilityMeasure μ ∧
      (∀ g : (ℕ → ℕ → ℝ) →ᵇ ℝ,
        Tendsto (fun n => ∫ A, g A ∂(Λ (φ n + 1))) atTop (𝓝 (∫ A, g A ∂μ))) ∧
      (∀ᵐ A ∂μ, (Matrix.of A).PosSemidef ∧ ∀ l, A l l = 1) ∧
      ∀ e : ℕ → ℕ, Function.Injective e → μ.map (fun A l l' => A (e l) (e l')) = μ := by
  have hsk := fun N : ℕ => sk_annealed_gram_array N.succ_pos (fun G σ => β * H (N + 1) G σ)
    (measurable_sk_energy β _ (hH (N + 1))) (R (N + 1)) (hR (N + 1)) (hΛ (N + 1) N.succ_pos)
  obtain ⟨φ, μ, hφ, hlim, hμK, hμe⟩ := exists_tendsto_exchangeable_arrays
    (K := {A : ℕ → ℕ → ℝ | (Matrix.of A).PosSemidef ∧ ∀ l, A l l = 1})
    (by
      have h : {A : ℕ → ℕ → ℝ | (Matrix.of A).PosSemidef ∧ ∀ l, A l l = 1} =
          TauCeti.elliptope ℕ :=
        Set.ext fun A => (TauCeti.mem_elliptope_iff (X := Matrix.of A)).symm
      exact h ▸ TauCeti.isCompact_elliptope) (fun N => ⟨Λ (N + 1), (hsk N).1⟩)
    (fun N => (hsk N).2.1) fun N e _ => (hsk N).2.2 e e.injective
  exact ⟨φ, μ, hφ, inferInstance, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim,
    hμK, hμe⟩

section Gibbs

open unitInterval
open scoped ENNReal RealInnerProductSpace

-- Mathlib has no `MeasurableSpace` on `Lp`, so the σ-algebra is an implicit variable and the
-- theorems below hold for the Borel σ-algebra, whatever way it is given.
variable {mL : MeasurableSpace (Lp ℝ 2 (volume : Measure I))}
  [BorelSpace (Lp ℝ 2 (volume : Measure I))]

/-- **The asymptotic Gibbs measure of the SK model** (Panchenko §1.5).  Along a subsequence
`N_k + 1`, the annealed overlap laws `Λ_{N_k + 1}` converge weakly to the law of the overlap array
of an i.i.d. sample from a *random* probability measure `G w` on the closed unit ball of
`L²(0, 1)`, `w` uniform: for every bounded continuous test function `g` of the array,
`∫ g dΛ_{N_k + 1} → ∫ 𝔼_{x ~ G w^{⊗ ∞}} g ((⟪x_l, x_{l'}⟫)_{l ≠ l'}) dw`.  The diagonal of the limit
array is `1`, since the overlap of a configuration with itself is `1` (the self-overlap
`⟪x_l, x_l⟫ = ‖x_l‖² ≤ 1` is not the diagonal).  The `MeasurableSpace` on `L²(0, 1)` is an arbitrary
Borel structure (Mathlib has no instance).

This is `ProbabilityTheory.exists_asymptotic_gibbs_measure` for the Gibbs measures
`Measure.count.tilted (β H_N)` and the overlaps `R N`. -/
theorem exists_sk_asymptotic_gibbs_measure {β : ℝ}
    (H : ∀ N : ℕ, (Fin N → Fin N → ℝ) → (Fin N → ℤˣ) → ℝ)
    (hH : ∀ N G ξ, H N G ξ = (Real.sqrt N)⁻¹ *
      ((fun i => ((ξ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((ξ i : ℤ) : ℝ))))
    (R : ∀ N : ℕ, (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ)
    (hR : ∀ N ξ ζ, R N ξ ζ = (N : ℝ)⁻¹ *
      ((fun i => ((ξ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((ζ i : ℤ) : ℝ)))
    (Λ : ℕ → Measure (ℕ → ℕ → ℝ))
    (hΛ : ∀ N, 0 < N → Λ N =
      ((Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1).bind fun G =>
        Measure.infinitePi fun _ : ℕ =>
          (Measure.count : Measure (Fin N → ℤˣ)).tilted fun ξ => β * H N G ξ).map
        fun ξ l l' => R N (ξ l) (ξ l')) :
    ∃ (φ : ℕ → ℕ) (G : I → ProbabilityMeasure (Lp ℝ 2 (volume : Measure I))),
      StrictMono φ ∧ Measurable G ∧
      (∀ w, (G w : Measure (Lp ℝ 2 (volume : Measure I))) (Metric.closedBall 0 1) = 1) ∧
      ∀ g : (ℕ → ℕ → ℝ) →ᵇ ℝ,
        Tendsto (fun n => ∫ A, g A ∂(Λ (φ n + 1))) atTop
          (𝓝 (∫ w, ∫ x : ℕ → Lp ℝ 2 (volume : Measure I),
              g (fun l l' => if l = l' then 1 else ⟪x l, x l'⟫)
              ∂(Measure.infinitePi fun _ : ℕ =>
                (G w : Measure (Lp ℝ 2 (volume : Measure I)))) ∂(volume : Measure I))) := by
  have h := fun N : ℕ => posSemidef_overlap_and_self_eq_one N.succ_pos (R (N + 1)) (hR (N + 1))
  simp_rw [hΛ _ (Nat.succ_pos _)]
  exact exists_asymptotic_gibbs_measure
    (fun N => Measure.pi fun _ : Fin (N + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    _ (fun N => measurable_count_tilted _ (measurable_sk_energy β _ (hH (N + 1))))
    (fun N => R (N + 1)) (fun _ => Measurable.of_discrete) (fun N => (h N).1) fun N => (h N).2

end Gibbs

end SpinGlasses
