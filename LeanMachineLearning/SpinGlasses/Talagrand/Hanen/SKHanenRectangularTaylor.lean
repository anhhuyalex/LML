/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenTaylor
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPairingBasic
import LeanMachineLearning.Optimization.Renormalization.PairingBlocks
public import LeanMachineLearning.Optimization.Renormalization.PairingWick
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIteratedDeriv
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Data.Fintype.DisjointTransversal
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIterBound
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathCalculus
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathVanishing
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.HigherOrderCavity.SKCavityHigherOrderMoments
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
public import
  LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.HigherOrderCavity.SKCavityHigherOrderMoments

/-!
# Taylor isolation for products of rectangular overlaps

The moment bound allows any family of rectangles and any bounded spin observable.
The Taylor argument uses the common arbitrary-observable estimate, rather than a second
copy of the two-site spin-product proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix
namespace SpinGlasses

/-- Square-moment decay for any finite product of truncated rectangles. Repeated rectangles
are allowed; only the two difference labels within each rectangle must be distinct. -/
theorem sk_hanen_rect_prod_sq_le {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (k : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N n m : ℕ) (pairMap : Fin (2 * m) → Fin n × Fin n),
      (∀ u v : Fin (2 * m), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      ∀ (u v : Fin k → Fin (2 * m)), (∀ j, u j ≠ v j) →
      ∀ W : (Fin n → Fin (N + 1) → ℤˣ) → ℝ, (∀ σ, |W σ| ≤ M) →
      skCavityPathMean N n β q h 1 (fun σ =>
        (W σ * ∏ j : Fin k, skCavityRectTrunc N n m q pairMap (u j) (v j)
          (fun r i => σ r i.castSucc)) ^ 2) ≤ C / ((N : ℝ) + 1) ^ k := by
  obtain ⟨C, hC, hCb⟩ := sk_cavity_lincomb_sq_le hΘ k M fun (_ : Fin k) (e : Bool × Bool) =>
    (if e.1 then (-1 : ℝ) else 1) * (if e.2 then (-1 : ℝ) else 1)
  refine ⟨C, hC, ?_⟩
  intro β h q hx N n m pairMap hdisj u v huv W hW
  have hb := hCb β h q hx N n
    (fun j e => if e.1 then (pairMap (u j)).2 else (pairMap (u j)).1)
    (fun j e => if e.2 then (pairMap (v j)).2 else (pairMap (v j)).1)
    (fun j => ite_endpoint_ne (hdisj _ _ (huv j))) W hW
  simpa only [skCavityPathMean_one, skCavityRectTrunc_eq_sum_bool] using hb

/-- Square-moment decay for the block product of any pairing, with no preferred ordering
or orientation of its blocks. The replica endpoints within a difference may coincide. -/
theorem sk_hanen_pairing_rect_prod_sq_le {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ)
    (m : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N n : ℕ)
      (P : Finpartition.Pairing (univ : Finset (Fin (2 * m))))
      (pairMap : Fin (2 * m) → Fin n × Fin n),
      (∀ u v : Fin (2 * m), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      ∀ W : (Fin n → Fin (N + 1) → ℤˣ) → ℝ, (∀ σ, |W σ| ≤ M) →
      skCavityPathMean N n β q h 1 (fun σ => (W σ * P.val.blockProduct
        (Renormalization.pairWeight fun u v =>
          skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc))) ^ 2) ≤
        C / ((N : ℝ) + 1) ^ m := by
  obtain ⟨C, hC, hCb⟩ := sk_hanen_rect_prod_sq_le hΘ m M
  refine ⟨C, hC, ?_⟩
  intro β h q hx N n P pairMap hdisj W hW
  obtain ⟨u, v, huv, hlabels⟩ := Renormalization.exists_labels_prod_pairWeight (m := m) P (by simp)
  have hprod (ρ : Fin n → Fin N → ℤˣ) :
      (∏ j : Fin m, skCavityRectTrunc N n m q pairMap (u j) (v j) ρ) =
        P.val.blockProduct (Renormalization.pairWeight fun u v =>
          skCavityRectTrunc N n m q pairMap u v ρ) :=
    hlabels _ fun a b => skCavityRectTrunc_comm N n m q pairMap a b ρ
  simpa only [hprod] using hCb β h q hx N n m pairMap hdisj u v huv W hW

/-- **Eq. (1.342).** Isolate the leading Taylor term for the rectangular product of any
pairing. The error is homogeneous in the bound on `fhat`. No positivity of the fixed point,
choice of consecutive blocks or endpoint-derivative estimates are required. -/
theorem sk_hanen_rect_product_taylor {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ)
      (P : Finpartition.Pairing (univ : Finset (Fin (2 * m))))
      (pairMap : Fin (2 * m) → Fin n × Fin n),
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
          P.val.blockProduct (Renormalization.pairWeight fun u v =>
            skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc))) -
        (m.factorial : ℝ)⁻¹ * iteratedDerivWithin m (fun t => skCavityPathMean N n β q h t (fun σ =>
            (∏ w : Fin (2 * m), ((σ (pairMap w).1 (Fin.last N) : ℝ) -
              (σ (pairMap w).2 (Fin.last N) : ℝ))) * fhat (fun r => σ r (Fin.last N)) *
            P.val.blockProduct (Renormalization.pairWeight fun u v =>
              skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc))))
          (Set.Icc 0 1) 0| ≤
        K * M / ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨D, hD, hDb⟩ := skCavityPathMean_taylor_coefficient_le hΘ m m n
  obtain ⟨C, hC, hCb⟩ := sk_hanen_pairing_rect_prod_sq_le hΘ m (2 ^ (2 * m))
  refine ⟨D * √C, mul_pos hD (Real.sqrt_pos.2 hC), ?_⟩
  intro β h q hx N P pairMap hdisj fhat M hfbound hfhat
  have hM : 0 ≤ M := (abs_nonneg (fhat fun _ => 1)).trans (hfbound _)
  set F := fun ρ : Fin n → Fin N → ℤˣ => P.val.blockProduct
    (Renormalization.pairWeight fun u v => skCavityRectTrunc N n m q pairMap u v ρ)
  set η := fun σ : Fin n → Fin (N + 1) → ℤˣ => ∏ w : Fin (2 * m),
    ((σ (pairMap w).1 (Fin.last N) : ℝ) - (σ (pairMap w).2 (Fin.last N) : ℝ))
  have hη (σ : Fin n → Fin (N + 1) → ℤˣ) : |η σ| ≤ 2 ^ (2 * m) := by
    simpa using Int.abs_prod_units_cast_sub_le_two_pow (R := ℝ) univ
      (fun w => σ (pairMap w).1 (Fin.last N))
      (fun w => σ (pairMap w).2 (Fin.last N))
  have hmoment : skCavityPathMean N n β q h 1 (fun σ => (η σ * fhat (fun r => σ r (Fin.last N)) *
      F (fun r i => σ r i.castSucc)) ^ 2) ≤ (C * M ^ 2) / ((N : ℝ) + 1) ^ m := by
    calc _ ≤ skCavityPathMean N n β q h 1 (fun σ =>
          M ^ 2 * (η σ * F (fun r i => σ r i.castSucc)) ^ 2) :=
          skCavityPathMean_mono N n β q h 1 fun σ => by
            rw [mul_right_comm, mul_pow, mul_comm]
            exact mul_le_mul_of_nonneg_right (sq_le_sq.2 ((hfbound _).trans (le_abs_self M)))
              (sq_nonneg _)
      _ ≤ M ^ 2 * (C / ((N : ℝ) + 1) ^ m) := by
          rw [skCavityPathMean_const_mul]
          exact mul_le_mul_of_nonneg_left (hCb β h q hx N n P pairMap hdisj η hη) (sq_nonneg M)
      _ = _ := by ring
  have hzero (j : ℕ) (hj : j < m) : iteratedDerivWithin j (fun u => skCavityPathMean N n β q h u
      (fun σ => η σ * fhat (fun r => σ r (Fin.last N)) * F (fun r i => σ r i.castSucc)))
      (Set.Icc 0 1) 0 = 0 := by
    have hb := iteratedDerivWithin_skCavityPathMean_zero_vanishing N j n β q h
      (fixedPoint_mem_Icc (hΘ.fixedPoint hx)) (univ : Finset (Fin (2 * m))) pairMap
      (fun u _ v _ huv => hdisj u v huv) ∅ (by simp) (r := 0)
      (by simp only [card_univ, Fintype.card_fin]; omega) F fhat hfhat
    refine (congrArg (fun f : ℝ → ℝ => iteratedDerivWithin j f (Set.Icc 0 1) 0) (funext fun u =>
      congrArg (skCavityPathMean N n β q h u) (funext fun σ => ?_))).trans hb
    simp only [η, prod_empty, mul_one]
    ring
  have hb := hDb β h q hx N _ (C * M ^ 2) (by positivity) hmoment hzero
  have hexp : (m : ℝ) + m + 1 = ((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
  rwa [Real.sqrt_mul hC.le, Real.sqrt_sq hM, hexp, ← mul_assoc D] at hb

end SpinGlasses
