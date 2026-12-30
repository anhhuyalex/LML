/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenNotation
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenTaylor
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPairingBasic
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenRectEval
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenRectFull
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Pair.SKOverlapCLTPairGaussian
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCovarianceRows
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Order.Partition.WickSum
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIteratedDeriv
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.BlockProducts
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.Order.Partition.PairingCardinality
import LeanMachineLearning.ForMathlib.Order.Partition.PairingRestrict
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathCalculus
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenRectComparison
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenRectLeading
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Evaluation of rectangular overlap products (Talagrand, Propositions 1.11.10, 1.11.11)

This module evaluates the cavity path expectation of rectangular overlap products:
* `SpinGlasses.sk_hanen_truncated_rect_eval`: Proposition 1.11.10 (Eq. (1.341)), evaluating
  the truncated rectangular product $\nu(\eta_V \hat f \prod_{J \in \mathcal I} U_J^-)$.
* `SpinGlasses.sk_hanen_full_rect_eval`: Proposition 1.11.11 (Eq. (1.347)), evaluating
  the full rectangular product $\nu(\eta_V \prod_{J \in \mathcal I} U_J)$ via the binomial
  expansion $U_J = U_J^- + (N+1)^{-1} \eta_J$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- The first index of the $w$-th pair in `Fin (2 * m)`. -/
def finPair0 {m : ℕ} (w : Fin m) : Fin (2 * m) :=
  ⟨2 * w.val, by omega⟩

/-- The second index of the $w$-th pair in `Fin (2 * m)`. -/
def finPair1 {m : ℕ} (w : Fin m) : Fin (2 * m) :=
  ⟨2 * w.val + 1, by omega⟩

/-- The two indices of a pair are distinct. -/
theorem finPair0_ne_finPair1 {m : ℕ} (w : Fin m) : finPair0 w ≠ finPair1 w := by
  intro h
  have : (finPair0 w).val = (finPair1 w).val := congr_arg Fin.val h
  dsimp [finPair0, finPair1] at this
  omega

/-- `finPair0` is injective. -/
theorem finPair0_injective {m : ℕ} : Function.Injective (@finPair0 m) := by
  intro w₁ w₂ h
  ext
  have : (finPair0 w₁).val = (finPair0 w₂).val := congr_arg Fin.val h
  dsimp [finPair0] at this
  omega

/-- `finPair1` is injective. -/
theorem finPair1_injective {m : ℕ} : Function.Injective (@finPair1 m) := by
  intro w₁ w₂ h
  ext
  have : (finPair1 w₁).val = (finPair1 w₂).val := congr_arg Fin.val h
  dsimp [finPair1] at this
  omega

/-- Any even index is distinct from any odd index. -/
theorem finPair0_ne_finPair1_of_ne {m : ℕ} (w₁ w₂ : Fin m) : finPair0 w₁ ≠ finPair1 w₂ := by
  intro h
  have : (finPair0 w₁).val = (finPair1 w₂).val := congr_arg Fin.val h
  dsimp [finPair0, finPair1] at this
  omega

/-- The limiting coefficient of Proposition 1.11.10 is at most the bound `M` of `f`. -/
theorem abs_integral_tilted_mul_inv_cosh_pow_le {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : (Fin n → ℤˣ) → ℝ} {M : ℝ} (hM : ∀ ε, |f ε| ≤ M) (u : ℝ → ℝ) (k : ℕ) :
    |∫ z, (∫ ε, f ε ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
        fun s : ℤˣ => (s : ℝ) * u z)) * (Real.cosh (u z) ^ k)⁻¹ ∂μ| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg (f fun _ => 1)).trans (hM _)
  have hf (z : ℝ) : ‖∫ ε, f ε ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
      fun s : ℤˣ => (s : ℝ) * u z)‖ ≤ M := by
    exact norm_integral_le_of_ae_norm_le (μ := Measure.pi fun _ : Fin n =>
      Measure.count.tilted fun s : ℤˣ => (s : ℝ) * u z) (C := M)
      (f := f) (Filter.Eventually.of_forall hM)
  have hinv (z : ℝ) : ‖(Real.cosh (u z) ^ k)⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (Real.cosh_pos _).le _))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh _))
  exact norm_integral_le_of_ae_norm_le (μ := μ) (C := M) (Filter.Eventually.of_forall
    fun z => (norm_mul _ _).trans_le ((mul_le_mul (hf z) (hinv z) (norm_nonneg _) hM0).trans_eq
      (mul_one M)))

/-- **The Wick sum of two pairings.** In the sum over all pairings `P'` of the decoupled mean of the
product of the truncated rectangles of `P` and of `P'`, only `P' = P` contributes to the leading
order. -/
theorem sk_hanen_truncated_pairings_sum_approx {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * √q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
      ∀ (N : ℕ) (P : Finpartition.Pairing (univ : Finset (Fin (2 * m))))
      (pairMap : Fin (2 * m) → Fin n × Fin n), (∀ j, (pairMap j).1 ≠ (pairMap j).2) →
      (∀ u v : Fin (2 * m), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      |(∑ P' : Finpartition.Pairing (univ : Finset (Fin (2 * m))),
          skCavityPathMean N n β q h 0 (fun σ =>
            P.val.blockProduct (Finpartition.pairWeight fun u v =>
              skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc)) *
            P'.val.blockProduct (Finpartition.pairWeight fun u v =>
              skCavityRectTrunc N n m q pairMap u v (fun r i => σ r i.castSucc)))) -
        (4 * skPairLimitVariance β q qhat / ((N : ℝ) + 1)) ^ m| ≤
      K / ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨K2, hK2, hb2⟩ := sk_hanen_trunc_old_vs_coupled hΘ m n
  obtain ⟨K3, hK3, hb3⟩ := sk_hanen_trunc_vs_full hΘ m n
  obtain ⟨K4, hK4, hb4⟩ := sk_hanen_full_pairing_sq hΘ m n
  obtain ⟨K5, hK5, hb5⟩ := sk_hanen_full_pairings_of_ne hΘ m n
  classical
  refine ⟨(Fintype.card (Finpartition.Pairing (univ : Finset (Fin (2 * m)))) + 1) *
    (K2 + K3 + (K4 + K5)), by positivity, ?_⟩
  intro β h q qhat hx hqhat N P pairMap hxy hdisj
  set D := ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) with hDdef
  have hD : 0 < D := by positivity
  set T := (4 * skPairLimitVariance β q qhat / ((N : ℝ) + 1)) ^ m with hT
  have h4 := hb4 β h q qhat hx hqhat N P pairMap hxy hdisj
  rw [← Finset.sum_ite_eq' Finset.univ P (fun _ => T) |>.trans (ite_eq_left (Finset.mem_univ P)),
    ← Finset.sum_sub_distrib]
  have hterm : ∀ e : ℝ, 0 ≤ e → ∀ t : Finpartition.Pairing (univ : Finset (Fin (2 * m))) → ℝ,
      (∀ P', |t P'| ≤ e) → |∑ P', t P'| ≤ (Fintype.card
        (Finpartition.Pairing (univ : Finset (Fin (2 * m)))) + 1) * e := fun e he t ht => by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P' _ => ht P')).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    linarith
  rw [mul_div_assoc]
  refine hterm _ (by positivity) _ fun P' => ?_
  have hK4D : 0 ≤ K4 / D := by positivity
  have hK5D : 0 ≤ K5 / D := by positivity
  rw [add_div, add_div, add_div]
  by_cases hPP : P' = P
  · subst hPP
    rw [ite_eq_left rfl]
    refine ((abs_sub_le _ _ _).trans (add_le_add ((abs_sub_comm _ _).trans_le
      (hb2 β h q hx N P' P' pairMap hdisj)) ((abs_sub_le _ _ _).trans
        (add_le_add (hb3 β h q hx N P' P' pairMap hdisj) h4)))).trans ?_
    linarith
  · rw [ite_eq_right hPP]
    refine ((abs_sub_le _ _ _).trans (add_le_add ((abs_sub_comm _ _).trans_le
      (hb2 β h q hx N P P' pairMap hdisj)) ((abs_sub_le _ _ _).trans
        (add_le_add (hb3 β h q hx N P P' pairMap hdisj) ((congrArg _ (sub_zero _)).trans_le
          (hb5 β h q hx N P P' hPP pairMap hxy hdisj)))))).trans ?_
    linarith

/-- **Talagrand's Proposition 1.11.10 (Eq. (1.341)).** Evaluation for any pairing of the
`2m` difference labels, with error linear in an arbitrary bound `M` on `fhat`.
Distinct endpoints, disjoint replica pairs and independence of `fhat` from their replicas
are implicit in the book's notation and necessary for the nonzero leading term. -/
theorem sk_hanen_truncated_rect_eval {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * √q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
      ∀ (N : ℕ)
      (P : Finpartition.Pairing (univ : Finset (Fin (2 * m))))
      (x y : Fin (2 * m) → Fin n), (∀ j, x j ≠ y j) →
      (∀ u v : Fin (2 * m), u ≠ v →
        x u ≠ x v ∧ x u ≠ y v ∧ y u ≠ x v ∧ y u ≠ y v) →
      ∀ (fhat : (Fin n → ℤˣ) → ℝ) (M : ℝ), (∀ ε, |fhat ε| ≤ M) →
      (∀ (ε : Fin n → ℤˣ) (i : Fin n) (t : ℤˣ),
        i ∈ (univ : Finset (Fin (2 * m))).biUnion (fun j => {x j, y j}) →
        fhat (Function.update ε i t) = fhat ε) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          (∏ v : Fin (2 * m), ((σ (x v) (Fin.last N) : ℝ) -
            (σ (y v) (Fin.last N) : ℝ))) * fhat (fun r => σ r (Fin.last N)) *
          P.val.blockProduct (Finpartition.pairWeight fun u v =>
            skCavityRectTrunc N n m q (fun j => (x j, y j)) u v (fun r i => σ r i.castSucc))) -
        (∫ z : ℝ, (∫ ε : Fin n → ℤˣ, fhat ε
            ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
              fun s : ℤˣ => (s : ℝ) * (β * z * Real.sqrt q + h))) *
          (Real.cosh (β * z * Real.sqrt q + h) ^ (4 * m))⁻¹ ∂gaussianReal 0 1) *
        (4 * β ^ 2 * skPairLimitVariance β q qhat / (N + 1 : ℝ)) ^ m| ≤
      K * M / ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨K1, hK1, hb1⟩ := sk_hanen_rect_leading hΘ m n
  obtain ⟨K2, hK2, hb2⟩ := sk_hanen_truncated_pairings_sum_approx hΘ m n
  obtain ⟨A, hA1, hAb⟩ := hΘ.exists_bound
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  refine ⟨K1 + A ^ m * K2, by positivity, ?_⟩
  intro β h q qhat hx hqhat N P x y hxy hdisj fhat M hM hfhat
  set A_sq := skPairLimitVariance β q qhat
  have hlead := hb1 β h q hx N P (fun j => (x j, y j)) hxy hdisj fhat M hM hfhat
  have hsum := hb2 β h q qhat hx hqhat N P (fun j => (x j, y j)) hxy hdisj
  dsimp only at hlead
  have hZ := abs_integral_tilted_mul_inv_cosh_pow_le (μ := gaussianReal 0 1) hM
    (fun z => β * z * Real.sqrt q + h) (4 * m)
  set D := ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) with hDdef
  set Z := ∫ z : ℝ, (∫ ε : Fin n → ℤˣ, fhat ε ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
      fun s : ℤˣ => (s : ℝ) * (β * z * Real.sqrt q + h))) *
    (Real.cosh (β * z * Real.sqrt q + h) ^ (4 * m))⁻¹ ∂gaussianReal 0 1
  set T := (4 * A_sq / ((N : ℝ) + 1)) ^ m with hT
  have hid : Z * (4 * β ^ 2 * A_sq / ((N : ℝ) + 1)) ^ m = β ^ (2 * m) * Z * T := by
    rw [hT, pow_mul, show 4 * β ^ 2 * A_sq / ((N : ℝ) + 1) = β ^ 2 * (4 * A_sq / ((N : ℝ) + 1))
      by ring, mul_pow]
    ring
  have hβZ : |β ^ (2 * m) * Z| ≤ A ^ m * M := by
    rw [abs_mul, pow_mul, abs_of_nonneg (pow_nonneg (sq_nonneg β) m)]
    exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg β) (hAb hx).1 m) hZ (abs_nonneg _)
      (by positivity)
  rw [hid]
  refine (abs_sub_le _ _ _).trans ((add_le_add hlead ?_).trans_eq
    (by ring : K1 * M / D + A ^ m * M * (K2 / D) = _))
  rw [← mul_sub, abs_mul]
  exact mul_le_mul hβZ hsum (abs_nonneg _) ((abs_nonneg _).trans hβZ)

/-- The binomial theorem as a sum over the subsets of `s`, with a common factor `J`. -/
private theorem sum_powerset_pow_mul_mul_pow {ι : Type*} (s : Finset ι) (c r y J : ℝ) :
    ∑ S ∈ s.powerset, c ^ (s.card - S.card) * (r ^ (s.card - S.card) * J * y ^ S.card) =
      (y + r * c) ^ s.card * J := by
  rw [← Finset.sum_pow_mul_eq_add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_pow]
  ring

/-- The mean of the squared spin differences of `2 k` disjoint pairs of replicas, against the
weight `ch^{-4m}`. -/
theorem integral_tilted_prod_spin_sub_sq_mul_inv_cosh {ι : Type*} {n : ℕ} (μ : Measure ℝ)
    (u : ℝ → ℝ) (x y : ι → Fin n) (hxy : ∀ j, x j ≠ y j)
    (hdisj : ∀ a b, a ≠ b → x a ≠ x b ∧ x a ≠ y b ∧ y a ≠ x b ∧ y a ≠ y b)
    {Λ : Finset ι} {k : ℕ} (hΛ : Λ.card = 2 * k) (m : ℕ) :
    ∫ z, (∫ ε : Fin n → ℤˣ, ∏ v ∈ Λ, ((ε (x v) : ℝ) - (ε (y v) : ℝ)) ^ 2
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun s : ℤˣ => (s : ℝ) * u z)) *
        (Real.cosh (u z) ^ (4 * m))⁻¹ ∂μ =
      4 ^ k * ∫ z, (Real.cosh (u z) ^ (4 * (k + m)))⁻¹ ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [integral_prod_spin_diff_sq _ x y hxy hdisj Λ, hΛ, show (4 : ℝ) ^ k = 2 ^ (2 * k) by
    rw [pow_mul]; norm_num]
  ring

/-- **Relabelling a set of blocks.** The labels of a set `S` of blocks of a pairing can be renamed
to `Fin (2 |S|)`, so that `S` becomes a pairing `Q` of all labels. The spin differences and the
rectangles of the renamed labels are those of the blocks of `S`. -/
theorem exists_relabel_rect_subset {p : ℕ}
    (P : Finpartition.Pairing (univ : Finset (Fin (2 * p)))) (S : Finset (Finset (Fin (2 * p))))
    (hS : S ⊆ P.val.parts) :
    ∃ (w : Fin (2 * S.card) → Fin (2 * p))
      (Q : Finpartition.Pairing (univ : Finset (Fin (2 * S.card)))), Function.Injective w ∧
      (∀ k, w k ∉ (P.val.parts \ S).biUnion id) ∧
      ∀ (N n : ℕ) (q : ℝ) (x y : Fin (2 * p) → Fin n) (σ : Fin n → Fin (N + 1) → ℤˣ),
        (∏ v, ((σ (x (w v)) (Fin.last N) : ℝ) - (σ (y (w v)) (Fin.last N) : ℝ))) *
          (∏ v ∈ (P.val.parts \ S).biUnion id,
            ((σ (x v) (Fin.last N) : ℝ) - (σ (y v) (Fin.last N) : ℝ)) ^ 2) *
          Q.val.blockProduct (Finpartition.pairWeight fun u v =>
            skCavityRectTrunc N n S.card q (fun j => (x (w j), y (w j))) u v
              (fun r i => σ r i.castSucc)) =
        (∏ B ∈ S, ∏ v ∈ B, ((σ (x v) (Fin.last N) : ℝ) - (σ (y v) (Fin.last N) : ℝ))) *
          (∏ B ∈ P.val.parts \ S,
            (∏ v ∈ B, ((σ (x v) (Fin.last N) : ℝ) - (σ (y v) (Fin.last N) : ℝ))) ^ 2) *
          ∏ B ∈ S, Finpartition.pairWeight (fun a b =>
            skCavityRectTrunc N n p q (fun j => (x j, y j)) a b
              (fun r i => σ r i.castSucc)) B := by
  obtain ⟨w, Q, hwinj, hwrange, hQ⟩ := Finpartition.exists_relabel_pairing_subset (K := ℝ) P S hS
  refine ⟨w, Q, hwinj, fun k hk => ?_, fun N n q x y σ => ?_⟩
  · obtain ⟨B', hB', hvB'⟩ := Finset.mem_biUnion.1 hk
    obtain ⟨B, hBS, hwk⟩ := (hwrange (w k)).1 ⟨k, rfl⟩
    obtain ⟨hB'P, hB'S⟩ := Finset.mem_sdiff.1 hB'
    exact Finset.disjoint_left.1 (P.val.disjoint (hS hBS) hB'P fun h => hB'S (h ▸ hBS)) hwk hvB'
  · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · exact Finset.prod_comp_eq_prod_prod_of_range_eq S
        (P.val.disjoint.subset (Finset.coe_subset.2 hS)) w hwinj hwrange
        (fun v => (σ (x v) (Fin.last N) : ℝ) - (σ (y v) (Fin.last N) : ℝ))
    · exact Finset.prod_biUnion_sdiff_pow P.val.parts S P.val.disjoint
        (fun v => (σ (x v) (Fin.last N) : ℝ) - (σ (y v) (Fin.last N) : ℝ)) 2
    · exact hQ (fun a b => skCavityRectTrunc N n p q (fun j => (x j, y j)) a b
        (fun r i => σ r i.castSucc))

/-- **Proposition 1.11.11, one subset of blocks.** For a subset `S` of the blocks of the pairing
`P`, the coupled mean of `∏_{B ∈ S} η_B · ∏_{B ∉ S} η_B² · ∏_{B ∈ S} U_B⁻` is
`4^{p - |S|} 𝔼 ch^{-4p} (4 β² A²/(N+1))^{|S|}` up to `16^{p-|S|} K_{|S|} / (N+1)^{(2|S|+1)/2}`.
It is Proposition 1.11.10 applied to the sub-pairing of `S` (relabelled by
`exists_relabel_pairing_subset`) with `f̂ = ∏_{B ∉ S} η_B²`, whose Gibbs mean at `u = 0` is
`(4 ch^{-4})^{p-|S|}`. -/
theorem sk_hanen_full_subset_term {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (p n : ℕ) :
    ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * √q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
      ∀ (N : ℕ)
      (P : Finpartition.Pairing (univ : Finset (Fin (2 * p))))
      (x y : Fin (2 * p) → Fin n), (∀ j, x j ≠ y j) →
      (∀ u v : Fin (2 * p), u ≠ v →
        x u ≠ x v ∧ x u ≠ y v ∧ y u ≠ x v ∧ y u ≠ y v) →
      ∀ S : Finset (Finset (Fin (2 * p))), S ⊆ P.val.parts →
      |skCavityPathMean N n β q h 1 (fun σ =>
          (∏ B ∈ S, ∏ v ∈ B, ((σ (x v) (Fin.last N) : ℝ) - (σ (y v) (Fin.last N) : ℝ))) *
          (∏ B ∈ P.val.parts \ S,
            (∏ v ∈ B, ((σ (x v) (Fin.last N) : ℝ) - (σ (y v) (Fin.last N) : ℝ))) ^ 2) *
          ∏ B ∈ S, Finpartition.pairWeight (fun a b =>
            skCavityRectTrunc N n p q (fun j => (x j, y j)) a b
              (fun r i => σ r i.castSucc)) B) -
        4 ^ (p - S.card) * (∫ z : ℝ, (Real.cosh (β * z * Real.sqrt q + h) ^ (4 * p))⁻¹
          ∂gaussianReal 0 1) * (4 * β ^ 2 * skPairLimitVariance β q qhat / (N + 1 : ℝ)) ^ S.card| ≤
      K S.card * 16 ^ (p - S.card) / ((N : ℝ) + 1) ^ (((2 * S.card + 1 : ℕ) : ℝ) / 2) := by
  choose K hKpos hKb using fun k : ℕ => sk_hanen_truncated_rect_eval hΘ k n
  refine ⟨K, hKpos, ?_⟩
  intro β h q qhat hx hqhat N P x y hxy hdisj S hS
  obtain ⟨w, Q, hwinj, hwS, hobs⟩ := exists_relabel_rect_subset P S hS
  have hparts : P.val.parts.card = p := P.card_parts_of_card_eq (m := p) (by simp)
  have hmp : S.card ≤ p := (Finset.card_le_card hS).trans_eq hparts
  have hΛcard : ((P.val.parts \ S).biUnion id).card = 2 * (p - S.card) := by
    simpa only [hparts] using Finset.card_biUnion_sdiff_of_forall_card_eq P.val.parts S
      P.val.disjoint (fun B hB => P.property B hB) hS
  have hM (ε : Fin n → ℤˣ) : |∏ v ∈ (P.val.parts \ S).biUnion id,
      ((ε (x v) : ℝ) - (ε (y v) : ℝ)) ^ 2| ≤ 16 ^ (p - S.card) := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun v _ => sq_nonneg _)]
    refine (Int.prod_units_cast_sub_sq_le_four_pow _ (fun v => ε (x v))
      fun v => ε (y v)).trans_eq ?_
    rw [hΛcard, pow_mul]
    norm_num
  have hinv (ε : Fin n → ℤˣ) (i : Fin n) (t : ℤˣ)
      (hi : i ∈ (univ : Finset (Fin (2 * S.card))).biUnion fun k => {x (w k), y (w k)}) :
      ∏ v ∈ (P.val.parts \ S).biUnion id,
        ((Function.update ε i t (x v) : ℝ) - (Function.update ε i t (y v) : ℝ)) ^ 2 =
      ∏ v ∈ (P.val.parts \ S).biUnion id, ((ε (x v) : ℝ) - (ε (y v) : ℝ)) ^ 2 := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hi
    obtain ⟨k, hk⟩ := hi
    refine Finset.prod_congr rfl fun v hv => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hdisj (w k) v (ne_of_mem_of_not_mem hv (hwS k)).symm
    obtain ⟨hx, hy⟩ : x v ≠ i ∧ y v ≠ i := by
      rcases hk with rfl | rfl
      exacts [⟨h1.symm, h2.symm⟩, ⟨h3.symm, h4.symm⟩]
    rw [Function.update_of_ne hx, Function.update_of_ne hy]
  have hb := hKb S.card β h q qhat hx hqhat N Q (fun k => x (w k)) (fun k => y (w k))
    (fun k => hxy _) (fun u v huv => hdisj (w u) (w v) (hwinj.ne huv)) _ _ hM hinv
  have hZ := integral_tilted_prod_spin_sub_sq_mul_inv_cosh (gaussianReal 0 1)
    (fun z => β * z * Real.sqrt q + h) x y hxy hdisj hΛcard S.card
  rw [Nat.sub_add_cancel hmp] at hZ
  rw [hZ] at hb
  simpa only [hobs N n q x y] using hb

/-- **Expansion over the subsets of the blocks.** Each full rectangle is the truncated rectangle
plus the spin correction `(N+1)^{-1} η_B`, so the product over the blocks is a sum over the sets `S`
of blocks where the truncated rectangle is chosen. -/
theorem prod_spin_sub_mul_blockProduct_rect_eq_sum_powerset {p N n : ℕ} (q : ℝ)
    (P : Finpartition.Pairing (univ : Finset (Fin (2 * p))))
    (x y : Fin (2 * p) → Fin n) (σ : Fin n → Fin (N + 1) → ℤˣ) :
    (∏ v : Fin (2 * p), ((σ (x v) (Fin.last N) : ℝ) - (σ (y v) (Fin.last N) : ℝ))) *
        P.val.blockProduct (Finpartition.pairWeight fun u v =>
          skRectOverlap% N σ (x u) (y u) (x v) (y v)) =
      ∑ S ∈ P.val.parts.powerset, ((N : ℝ) + 1)⁻¹ ^ (p - S.card) *
        ((∏ B ∈ S, ∏ v ∈ B, ((σ (x v) (Fin.last N) : ℝ) - (σ (y v) (Fin.last N) : ℝ))) *
          (∏ B ∈ P.val.parts \ S,
            (∏ v ∈ B, ((σ (x v) (Fin.last N) : ℝ) - (σ (y v) (Fin.last N) : ℝ))) ^ 2) *
          ∏ B ∈ S, Finpartition.pairWeight (fun a b =>
            skCavityRectTrunc N n p q (fun j => (x j, y j)) a b
              (fun r i => σ r i.castSucc)) B) := by
  let C := fun u v : Fin (2 * p) => skRectOverlap% N σ (x u) (y u) (x v) (y v)
  have hparts : P.val.parts.card = p := P.card_parts_of_card_eq (m := p) (by simp)
  have hcard2 : ∀ B ∈ P.val.parts, B.card = 2 := fun B hB => P.property B hB
  have hη : (∏ v : Fin (2 * p), ((σ (x v) (Fin.last N) : ℝ) - (σ (y v) (Fin.last N) : ℝ))) =
      ∏ B ∈ P.val.parts, ∏ v ∈ B, ((σ (x v) (Fin.last N) : ℝ) -
        (σ (y v) (Fin.last N) : ℝ)) :=
    (P.val.prod_prod_parts fun v => (σ (x v) (Fin.last N) : ℝ) - (σ (y v) (Fin.last N) : ℝ)).symm
  have hCsymm (a b : Fin (2 * p)) : C a b = C b a :=
    rect_overlap_comm σ _ (x a, y a) (x b, y b)
  have hblock : ∀ B ∈ P.val.parts, Finpartition.pairWeight C B =
      Finpartition.pairWeight (fun a b => skCavityRectTrunc N n p q (fun j => (x j, y j)) a b
        (fun r i => σ r i.castSucc)) B +
      ((N : ℝ) + 1)⁻¹ * ∏ v ∈ B, ((σ (x v) (Fin.last N) : ℝ) -
        (σ (y v) (Fin.last N) : ℝ)) := by
    intro B hB
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (hcard2 B hB)
    rw [Finpartition.pairWeight_pair C hCsymm hab,
      Finpartition.pairWeight_pair _ (fun a b => skCavityRectTrunc_comm N n p q _ a b _) hab,
      Finset.prod_pair hab]
    exact full_rect_eq_skCavityRectTrunc_add_last_spin N n p q (fun j => (x j, y j)) σ a b
  have hbp : P.val.blockProduct (Finpartition.pairWeight C) =
      ∏ B ∈ P.val.parts, (Finpartition.pairWeight (fun a b =>
        skCavityRectTrunc N n p q (fun j => (x j, y j)) a b (fun r i => σ r i.castSucc)) B +
        ((N : ℝ) + 1)⁻¹ * ∏ v ∈ B, ((σ (x v) (Fin.last N) : ℝ) -
          (σ (y v) (Fin.last N) : ℝ))) :=
    Finset.prod_congr rfl hblock
  rw [hη, hbp, Finset.prod_mul_prod_add_mul_eq_sum_powerset P.val.parts _ _ _, hparts]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- The leading terms of the subsets of the blocks add up to the leading term of the full product,
by the binomial theorem. -/
theorem full_rect_leading_eq_sum_powerset {ι : Type*} (s : Finset ι) (r b A M J : ℝ) :
    (4 * (r + b * (A / M))) ^ s.card * J =
      ∑ S ∈ s.powerset, r ^ (s.card - S.card) *
        (4 ^ (s.card - S.card) * J * (4 * b * A / M) ^ S.card) := by
  rw [sum_powerset_pow_mul_mul_pow, show 4 * (r + b * (A / M)) = 4 * b * A / M + 4 * r by ring]

/-- **Talagrand's Proposition 1.11.11 (Eq. (1.347)).** Evaluation of the full rectangular
product for any pairing of the difference labels. The distinct, mutually disjoint replica
pairs are implicit in the book's notation; the leading term is independent of the pairing. -/
theorem sk_hanen_full_rect_eval {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (p n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * √q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
      ∀ (N : ℕ)
      (P : Finpartition.Pairing (univ : Finset (Fin (2 * p))))
      (x y : Fin (2 * p) → Fin n), (∀ j, x j ≠ y j) →
      (∀ u v : Fin (2 * p), u ≠ v →
        x u ≠ x v ∧ x u ≠ y v ∧ y u ≠ x v ∧ y u ≠ y v) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          (∏ v : Fin (2 * p), ((σ (x v) (Fin.last N) : ℝ) -
            (σ (y v) (Fin.last N) : ℝ))) *
          P.val.blockProduct (Finpartition.pairWeight fun u v =>
              skRectOverlap% N σ (x u) (y u) (x v) (y v))) -
        (4 * ((N + 1 : ℝ)⁻¹ + β ^ 2 * (skPairLimitVariance β q qhat / (N + 1 : ℝ)))) ^ p *
          ∫ z : ℝ, (Real.cosh (β * z * Real.sqrt q + h) ^ (4 * p))⁻¹
            ∂gaussianReal 0 1| ≤
      K / ((N : ℝ) + 1) ^ (((2 * p + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨K, hKpos, hKb⟩ := sk_hanen_full_subset_term hΘ p n
  have hK : 0 < ∑ k ∈ range (p + 1), K k := Finset.sum_pos (fun k _ => hKpos k) ⟨0, by simp⟩
  refine ⟨2 ^ p * 16 ^ p * ∑ k ∈ range (p + 1), K k, by positivity, ?_⟩
  intro β h q qhat hx hqhat N P x y hxy hdisj
  have hparts : P.val.parts.card = p := P.card_parts_of_card_eq (m := p) (by simp)
  have hlead := full_rect_leading_eq_sum_powerset P.val.parts ((N : ℝ) + 1)⁻¹ (β ^ 2)
    (skPairLimitVariance β q qhat) ((N : ℝ) + 1)
    (∫ z : ℝ, (Real.cosh (β * z * Real.sqrt q + h) ^ (4 * p))⁻¹ ∂gaussianReal 0 1)
  rw [hparts] at hlead
  set D : ℝ := ((N : ℝ) + 1) ^ (((2 * p + 1 : ℕ) : ℝ) / 2) with hDdef
  have hD : 0 < D := by positivity
  simp only [prod_spin_sub_mul_blockProduct_rect_eq_sum_powerset q P x y]
  rw [skCavityPathMean_finset_sum, hlead, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((∑ k ∈ range (p + 1), K k) * 16 ^ p / D) fun S hS => ?_).trans_eq ?_)
  · have hSsub := Finset.mem_powerset.1 hS
    have hmS : S.card ≤ p := (Finset.card_le_card hSsub).trans_eq hparts
    have hKS : K S.card ≤ ∑ k ∈ range (p + 1), K k :=
      Finset.single_le_sum (f := K) (fun k _ => (hKpos k).le) (Finset.mem_range.2 (by omega))
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((N : ℝ) + 1)⁻¹ ^ (p - S.card))]
    refine (mul_le_mul_of_nonneg_left (hKb β h q qhat hx hqhat N P x y hxy hdisj S hSsub)
      (by positivity)).trans ?_
    rw [Real.inv_pow_mul_div_rpow_half (by positivity) _ hmS]
    exact div_le_div_of_nonneg_right (mul_le_mul hKS
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity) hK.le) hD.le
  · rw [Finset.card_powerset, hparts, nsmul_eq_mul]
    push_cast
    ring

end SpinGlasses
