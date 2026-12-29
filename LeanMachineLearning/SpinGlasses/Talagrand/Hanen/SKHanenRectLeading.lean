/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenRectangularTaylor
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPairing
public import LeanMachineLearning.Optimization.Renormalization.PairingWick
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPairingBasic
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathVanishing
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# Leading Taylor term of the rectangular product (Talagrand, Eq. (1.342) and (1.337))

Step E3b of the proof of Proposition 1.11.10: the Taylor leading term of
`sk_hanen_rect_product_taylor` is evaluated with Theorem 1.11.9
(`sk_hanen_pairing_derivative`) and the Wick sum is split into its pairings.
Everything is expressed through the cavity path mean at `u = 0` of an old-spin function, so no
new definition is needed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix
namespace SpinGlasses

/-- The decoupled means of `G ∏_{J ∈ P} U_J` over all pairings `P` add up to the decoupled mean of
`G` times the Wick sum of `U`. -/
theorem sum_pairing_skCavityPathMean_zero_eq_wick (N n m : ℕ) (β q h : ℝ)
    (G : (Fin n → Fin N → ℤˣ) → ℝ)
    (U : Fin (2 * m) → Fin (2 * m) → (Fin n → Fin N → ℤˣ) → ℝ) :
    ∑ P : Finpartition.Pairing (univ : Finset (Fin (2 * m))),
      skCavityPathMean N n β q h 0 (fun σ => G (fun r i => σ r i.castSucc) *
        P.val.blockProduct (Renormalization.pairWeight fun u v =>
          U u v (fun r i => σ r i.castSucc))) =
      ∫ g' : FinPairs N → ℝ, ∫ ρ : Fin n → Fin N → ℤˣ,
        G ρ * Renormalization.wick (fun u v => U u v ρ) (univ : Finset (Fin (2 * m)))
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (skCavityOldEnergy N β h g'))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  refine (sum_congr rfl fun P _ => skCavityPathMean_zero_old N n β q h fun ρ =>
    G ρ * P.val.blockProduct (Renormalization.pairWeight fun u v => U u v ρ)).trans ?_
  rw [← integral_skCavityOld_finset_sum]
  simp only [Renormalization.wick_def, Finpartition.pairingSum_def, mul_sum]

/-- **Steps E3b of Proposition 1.11.10.** For an arbitrary pairing `P₀` the Taylor leading term of
`η_V f̂ ∏_{J ∈ P₀} U_J⁻` is `β^{2m} 𝔼(⟨f̂⟩₀ ch^{-4m}Y) ∑_P ν₀(∏_{P₀} U⁻ ∏_P U⁻)`, where the sum
is over all pairings `P` of the `2m` difference labels and `ν₀` is the cavity-path mean at
`u = 0` (the decoupled average, in which the old spins form the `N`-spin system).
The factor `m!` of Theorem 1.11.9 cancels the `1/m!` of the Taylor term. -/
theorem sk_hanen_rect_leading {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ)
      (P₀ : Finpartition.Pairing (univ : Finset (Fin (2 * m))))
      (pairMap : Fin (2 * m) → Fin n × Fin n), (∀ v, (pairMap v).1 ≠ (pairMap v).2) →
      (∀ u v : Fin (2 * m), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      ∀ (fhat : (Fin n → ℤˣ) → ℝ) (M : ℝ), (∀ ε, |fhat ε| ≤ M) →
      (∀ ε i t, i ∈ (univ : Finset (Fin (2 * m))).biUnion
        (fun v => {(pairMap v).1, (pairMap v).2}) →
        fhat (Function.update ε i t) = fhat ε) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          (∏ w : Fin (2 * m), ((σ (pairMap w).1 (Fin.last N) : ℝ) -
            (σ (pairMap w).2 (Fin.last N) : ℝ))) * fhat (fun r => σ r (Fin.last N)) *
          P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
            skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc))) -
        β ^ (2 * m) * (∫ z : ℝ, (∫ ε : Fin n → ℤˣ, fhat ε
            ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
              fun s : ℤˣ => (s : ℝ) * (β * z * Real.sqrt q + h))) *
          (Real.cosh (β * z * Real.sqrt q + h) ^ (4 * m))⁻¹ ∂gaussianReal 0 1) *
          ∑ P : Finpartition.Pairing (univ : Finset (Fin (2 * m))),
            skCavityPathMean N n β q h 0 (fun σ =>
              P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
                skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc)) *
              P.val.blockProduct (Renormalization.pairWeight fun u v =>
                skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc)))| ≤
      K * M / ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨K, hK, hKb⟩ := sk_hanen_rect_product_taylor hΘ m n
  refine ⟨K, hK, ?_⟩
  intro β h q hx N P₀ pairMap hxy hdisj fhat M hM hfhat
  have hb := hKb β h q hx N P₀ pairMap hdisj fhat M hM hfhat
  have hder := sk_hanen_pairing_derivative N m n β q h (fixedPoint_mem_Icc (hΘ.fixedPoint hx))
    pairMap hxy hdisj (fun ρ => P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
      skCavityRectTrunc N n m q pairMap u v ρ)) fhat hfhat
  have hfun (σ : Fin n → Fin (N + 1) → ℤˣ) :
      P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
          skCavityRectTrunc N n m q pairMap u v (fun k i => σ k i.castSucc)) *
        (∏ w : Fin (2 * m), ((σ (pairMap w).1 (Fin.last N) : ℝ) -
          (σ (pairMap w).2 (Fin.last N) : ℝ))) * fhat (fun k => σ k (Fin.last N)) =
      (∏ w : Fin (2 * m), ((σ (pairMap w).1 (Fin.last N) : ℝ) -
          (σ (pairMap w).2 (Fin.last N) : ℝ))) * fhat (fun r => σ r (Fin.last N)) *
        P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
          skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc)) := by
    ring
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hfac (c Z I : ℝ) : c * Z * I = (m.factorial : ℝ)⁻¹ * (c * (m.factorial : ℝ) * Z * I) := by
    field_simp
  simp only [hfun] at hder
  rw [sum_pairing_skCavityPathMean_zero_eq_wick N n m β q h
    (fun ρ => P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
      skCavityRectTrunc N n m q pairMap u v ρ)) (skCavityRectTrunc N n m q pairMap),
    pow_mul, hfac, ← hder]
  exact hb

end SpinGlasses
