/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenEvaluation
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.SiteSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathVanishing
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaMarginal
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIterBound
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPairing
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathCalculus

/-!
# Moments of a spin covariance as cavity path averages

The `k`-th moment of `⟨σ₁σ₂⟩ - ⟨σ₁⟩⟨σ₂⟩` in the SK model with `N + 2` spins is `2^{-k}` times the
average over `2k` replicas of a product of spin differences at two sites. By the symmetry between
sites, these can be the last two sites, so that the average is the value at `u = 1` of the cavity
path. The derivative of order `m` of the path at `u = 0` is a sum over the pairings of the replica
pairs. These two identities start the proof of Hanen's theorem (Talagrand, Section 1.11).

## Main results

* `SpinGlasses.finPair_disjoint`: the pairs `(2w, 2w + 1)` are pairwise disjoint.
* `SpinGlasses.integral_sk_covariance_pow_eq_skCavityPathMean`: the first identity.
* `SpinGlasses.sk_hanen_pairing_derivative_eq_sum`: the second identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real

namespace SpinGlasses

/-- The index pairs `(2w, 2w + 1)` are pairwise disjoint. -/
theorem finPair_disjoint {k : ℕ} (u v : Fin k) (huv : u ≠ v) :
    finPair0 u ≠ finPair0 v ∧ finPair0 u ≠ finPair1 v ∧
      finPair1 u ≠ finPair0 v ∧ finPair1 u ≠ finPair1 v :=
  ⟨finPair0_injective.ne huv, finPair0_ne_finPair1_of_ne u v,
    (finPair0_ne_finPair1_of_ne v u).symm, finPair1_injective.ne huv⟩

/-- **Covariance moments as path averages.** The `k`-th moment of the covariance of two spins in
the system with `N + 2` spins is `2^{-k}` times the coupled value of the cavity path of the
product of the spin differences of `k` disjoint replica pairs at the last two sites. The value of
`q` plays no role at the coupled end of the path. -/
theorem integral_sk_covariance_pow_eq_skCavityPathMean (N k : ℕ) (β q h : ℝ) {i₁ i₂ : Fin (N + 2)}
    (hij : i₁ ≠ i₂) :
    ∫ g : FinPairs (N + 2) → ℝ,
        ((∫ σ, (σ i₁ : ℝ) * (σ i₂ : ℝ)
            ∂(Measure.count.tilted (skGibbsEnergy (N + 2) β h g))) -
          (∫ σ, (σ i₁ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 2) β h g))) *
          (∫ σ, (σ i₂ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 2) β h g)))) ^ k
        ∂(Measure.pi fun _ : FinPairs (N + 2) => gaussianReal 0 1) =
      (2 : ℝ)⁻¹ ^ k * skCavityPathMean (N + 1) (2 * k) β q h 1 (fun σ =>
        (∏ w : Fin k, ((σ (finPair0 w) (Fin.last N).castSucc : ℝ) -
          (σ (finPair1 w) (Fin.last N).castSucc : ℝ))) *
        ∏ w : Fin k, ((σ (finPair0 w) (Fin.last (N + 1)) : ℝ) -
          (σ (finPair1 w) (Fin.last (N + 1)) : ℝ))) := by
  obtain ⟨perm, hperm⟩ := Equiv.Perm.exists_extending_pair
    ![(Fin.last N).castSucc, Fin.last (N + 1)] ![i₁, i₂]
    (Matrix.injective_pair_iff_ne.2 (Fin.castSucc_lt_last _).ne)
    (Matrix.injective_pair_iff_ne.2 hij)
  have hsym := sk_covariance_pow_site_perm (N + 1) k β h _ (fun _ _ => rfl) perm
    (Fin.last N).castSucc (Fin.last (N + 1))
  have h0 : perm (Fin.last N).castSucc = i₁ := hperm 0
  have h1 : perm (Fin.last (N + 1)) = i₂ := hperm 1
  simp only [h0, h1] at hsym
  simp only [skGibbsEnergy_succ_eq (N + 1)]
  rw [hsym]
  simp_rw [fun i j (E : (Fin (N + 2) → ℤˣ) → ℝ) => cov_pow_eq_two_inv_pow_mul_integral
    (Measure.count.tilted E) (a := fun x => (x i : ℝ))
    (b := fun x => (x j : ℝ)) .of_discrete .of_discrete]
  rw [integral_const_mul, skCavityPathMean_one]
  simp_rw [Finset.prod_mul_distrib]
  rfl

/-- **The cavity derivative as a sum over pairings.** For `2m` disjoint replica pairs, the
derivative of order `m` at `u = 0` of the path average of an old-spin observable `F` times the last
spin differences is `β^{2m} m! 𝔼 ch^{-4m} Y` times the sum over the pairings of the replica pairs of
the averages of `F` times the products of rectangular overlaps. -/
theorem sk_hanen_pairing_derivative_eq_sum (N m n : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (pairMap : Fin (2 * m) → Fin n × Fin n)
    (hxy : ∀ v, (pairMap v).1 ≠ (pairMap v).2)
    (hdisj : ∀ u v : Fin (2 * m), u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (F : (Fin n → Fin N → ℤˣ) → ℝ) :
    iteratedDerivWithin m (fun t => skCavityPathMean N n β q h t
      (fun σ => F (fun k i => σ k i.castSucc) *
        ∏ w : Fin (2 * m), ((σ (pairMap w).1 (Fin.last N) : ℝ) -
          (σ (pairMap w).2 (Fin.last N) : ℝ)))) (Set.Icc 0 1) 0 =
    (β ^ 2) ^ m * (m.factorial : ℝ) *
      (∫ z : ℝ, (Real.cosh (β * z * √q + h) ^ (4 * m))⁻¹ ∂gaussianReal 0 1) *
      ∑ P : Finpartition.Pairing (univ : Finset (Fin (2 * m))),
        ∫ g' : FinPairs N → ℝ, ∫ ρ : Fin n → Fin N → ℤˣ,
            F ρ * P.val.blockProduct (Renormalization.pairWeight fun u v =>
              skCavityRectTrunc N n m q pairMap u v ρ)
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (skCavityOldEnergy N β h g'))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  have hder := sk_hanen_pairing_derivative N m n β q h hq pairMap hxy hdisj F (fun _ => 1)
    (fun _ _ _ _ => rfl)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul] at hder
  rw [hder]
  congr 1
  have hsum := skCavityPathMean_finset_sum N n β q h 0
    (univ : Finset (Finpartition.Pairing (univ : Finset (Fin (2 * m))))) (fun _ => 1)
    (fun P σ => F (fun k i => σ k i.castSucc) * P.val.blockProduct (Renormalization.pairWeight
      fun u v => skCavityRectTrunc N n m q pairMap u v (fun k i => σ k i.castSucc)))
  simp only [one_mul, ← Finset.mul_sum] at hsum
  have hold (G : (Fin n → Fin N → ℤˣ) → ℝ) := (skCavityPathMean_zero_old N n β q h G).symm
  rw [hold fun ρ => F ρ * Renormalization.wick
    (fun u v => skCavityRectTrunc N n m q pairMap u v ρ) univ]
  refine hsum.trans (Finset.sum_congr rfl fun P _ => ?_)
  exact (hold fun ρ => F ρ * P.val.blockProduct (Renormalization.pairWeight fun u v =>
    skCavityRectTrunc N n m q pairMap u v ρ)).symm

end SpinGlasses
