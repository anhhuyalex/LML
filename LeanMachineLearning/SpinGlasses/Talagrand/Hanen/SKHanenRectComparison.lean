/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenNotation
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenRectLeading
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTComparison
public import LeanMachineLearning.Optimization.Renormalization.PairingWick
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIteratedDeriv
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPairingBasic
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Data.Fintype.DisjointTransversal
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIterBound
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathCalculus
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenRectangularTaylor
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenTaylor
import Mathlib.CategoryTheory.Category.Basic
public import
  LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTComparison

/-!
# Comparison of rectangular products (Talagrand, Eq. (1.344))

Step E3c of the proof of Proposition 1.11.10: for two pairings `P₀`, `P` of the `2m` difference
labels, the product of the truncated rectangles `∏_{P₀} U⁻ ∏_P U⁻` has (i) nearly the same mean
under the decoupled system (`u = 0`) as under the coupled `(N+1)`-spin system (`u = 1`), and
(ii) nearly the same coupled mean as the product of the full rectangles `∏_{P₀} U ∏_P U`.
Both errors are `O((N+1)^{-(2m+1)/2})`. The book states this as "we have explained in detail
why" (D1 of the generality audit); these are the precise lemmas.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix
namespace SpinGlasses

/-- Second moment of a product of two pairing block products of truncated rectangles. It is the
product of `m + m` rectangles, so it decays like `(N+1)^{-(m+m)}`. -/
theorem sk_hanen_two_pairings_sq_le {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N n : ℕ)
      (P₀ P : Finpartition.Pairing (univ : Finset (Fin (2 * m))))
      (pairMap : Fin (2 * m) → Fin n × Fin n),
      (∀ u v : Fin (2 * m), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      skCavityPathMean N n β q h 1 (fun σ =>
        (P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
            skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc)) *
          P.val.blockProduct (Renormalization.pairWeight fun u v =>
            skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc))) ^ 2) ≤
        C / ((N : ℝ) + 1) ^ (m + m) := by
  obtain ⟨C, hC, hCb⟩ := sk_hanen_rect_prod_sq_le hΘ (m + m) 1
  refine ⟨C, hC, ?_⟩
  intro β h q hx N n P₀ P pairMap hdisj
  obtain ⟨u, v, huv, hlab⟩ :=
    Renormalization.exists_labels_prod_pairWeight_mul (m := m) P₀ P (by simp)
  have hb := hCb β h q hx N n m pairMap hdisj u v huv (fun _ => 1) (by simp)
  have hprod (ρ : Fin n → Fin N → ℤˣ) :
      (∏ j : Fin (m + m), skCavityRectTrunc N n m q pairMap (u j) (v j) ρ) =
        P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
          skCavityRectTrunc N n m q pairMap u v ρ) *
        P.val.blockProduct (Renormalization.pairWeight fun u v =>
          skCavityRectTrunc N n m q pairMap u v ρ) :=
    hlab _ fun a b => skCavityRectTrunc_comm N n m q pairMap a b ρ
  simpa only [hprod, one_mul] using hb

/-- **Eq. (1.344), first half.** The decoupled and coupled means of a product of two pairing
block products of truncated rectangles agree up to `O((N+1)^{-(2m+1)/2})`: one application of
the order-zero Taylor estimate with the second-moment bound of `sk_hanen_two_pairings_sq_le`. -/
theorem sk_hanen_trunc_old_vs_coupled {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ)
      (P₀ P : Finpartition.Pairing (univ : Finset (Fin (2 * m))))
      (pairMap : Fin (2 * m) → Fin n × Fin n),
      (∀ u v : Fin (2 * m), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
              skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc)) *
            P.val.blockProduct (Renormalization.pairWeight fun u v =>
              skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc))) -
        skCavityPathMean N n β q h 0 (fun σ =>
          P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
              skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc)) *
            P.val.blockProduct (Renormalization.pairWeight fun u v =>
              skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc)))| ≤
        K / ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨D, hD, hDb⟩ := skCavityPathMean_taylor_coefficient_le hΘ 0 (m + m) n
  obtain ⟨C, hC, hCb⟩ := sk_hanen_two_pairings_sq_le hΘ m
  refine ⟨D * Real.sqrt C, mul_pos hD (Real.sqrt_pos.2 hC), ?_⟩
  intro β h q hx N P₀ P pairMap hdisj
  have hb := hDb β h q hx N _ C hC.le (hCb β h q hx N n P₀ P pairMap hdisj)
    (fun j hj => absurd hj (Nat.not_lt_zero j))
  have hexp : ((0 : ℕ) : ℝ) + ((m + m : ℕ) : ℝ) + 1 = ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast; ring
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDerivWithin_zero,
    hexp] at hb
  exact hb

/-- **Truncated and full rectangles.** Replacing `k` truncated rectangles by the full rectangles on
`N + 1` sites changes the coupled mean of their product by `O((N+1)^{-(k+1)/2})`. Repeated
rectangles are allowed; only the two difference labels within each rectangle must be distinct. -/
theorem sk_hanen_rect_prod_trunc_sub_full_le {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N n m : ℕ) (pairMap : Fin (2 * m) → Fin n × Fin n),
      (∀ u v : Fin (2 * m), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      ∀ u v : Fin k → Fin (2 * m), (∀ j, u j ≠ v j) →
      |skCavityPathMean N n β q h 1 (fun σ => ∏ j, skCavityRectTrunc N n m q pairMap (u j) (v j)
          (fun r i => σ r i.castSucc)) -
        skCavityPathMean N n β q h 1 (fun σ => ∏ j, skRectOverlap% N σ (pairMap (u j)).1
          (pairMap (u j)).2 (pairMap (v j)).1 (pairMap (v j)).2)| ≤
        K / ((N : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨K, hK, hKb⟩ := sk_overlap_prod_sub_truncated_le hΘ (κ := Fin k)
    (ι := fun _ => Bool × Bool)
    (fun _ e => (if e.1 then (-1 : ℝ) else 1) * (if e.2 then (-1 : ℝ) else 1)) 1
  refine ⟨K, hK, ?_⟩
  intro β h q hx N n m pairMap hdisj u v huv
  have hb := hKb β h q hx N n
    (fun j e => if e.1 then (pairMap (u j)).2 else (pairMap (u j)).1)
    (fun j e => if e.2 then (pairMap (v j)).2 else (pairMap (v j)).1)
    (fun j => ite_endpoint_ne (hdisj _ _ (huv j))) (skCavityPathMean N n β q h 1)
    (skCavityPathMean_one N n β q h) _ _ _
    (fun j σ => skRectOverlap_eq_sum_bool q σ (pairMap (u j)) (pairMap (v j)))
    (fun j σ => skCavityRectTrunc_eq_sum_bool N n m q pairMap (u j) (v j)
      (fun r i => σ r i.castSucc)) (fun _ _ => rfl) (fun _ => 1) (fun _ => abs_one.le)
  simp only [one_mul, Fintype.card_fin] at hb
  rw [abs_sub_comm]
  exact (abs_skCavityPathMean_sub_le N n β q h 1 _ _).trans hb

/-- **Eq. (1.344), second half.** Replacing the truncated rectangles by the full rectangles on
`N + 1` sites changes the coupled mean of a product of two pairing block products by
`O((N+1)^{-(2m+1)/2})`: this is `sk_hanen_rect_prod_trunc_sub_full_le` for the `m + m` blocks. -/
theorem sk_hanen_trunc_vs_full {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ)
      (P₀ P : Finpartition.Pairing (univ : Finset (Fin (2 * m))))
      (pairMap : Fin (2 * m) → Fin n × Fin n),
      (∀ u v : Fin (2 * m), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
              skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc)) *
            P.val.blockProduct (Renormalization.pairWeight fun u v =>
              skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc))) -
        skCavityPathMean N n β q h 1 (fun σ =>
          P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
              skRectOverlap% N σ (pairMap u).1 (pairMap u).2 (pairMap v).1 (pairMap v).2) *
            P.val.blockProduct (Renormalization.pairWeight fun u v =>
              skRectOverlap% N σ (pairMap u).1 (pairMap u).2 (pairMap v).1 (pairMap v).2))| ≤
        K / ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨K, hK, hKb⟩ := sk_hanen_rect_prod_trunc_sub_full_le hΘ (m + m)
  refine ⟨K, hK, ?_⟩
  intro β h q hx N P₀ P pairMap hdisj
  obtain ⟨u, v, huv, hlab⟩ :=
    Renormalization.exists_labels_prod_pairWeight_mul (m := m) P₀ P (by simp)
  have hTrunc (σ : Fin n → Fin (N + 1) → ℤˣ) := hlab
    (fun x y => skCavityRectTrunc N n m q pairMap x y (fun r i => σ r i.castSucc))
    fun x y => skCavityRectTrunc_comm N n m q pairMap x y _
  have hFull (σ : Fin n → Fin (N + 1) → ℤˣ) := hlab
    (fun x y => skRectOverlap% N σ (pairMap x).1 (pairMap x).2 (pairMap y).1 (pairMap y).2)
    fun x y => rect_overlap_comm σ _ (pairMap x) (pairMap y)
  have hb := hKb β h q hx N n m pairMap hdisj u v huv
  simp only [hTrunc, hFull] at hb
  rwa [← two_mul] at hb

end SpinGlasses
