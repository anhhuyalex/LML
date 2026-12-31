/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.QuadraticFormBound
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurvatureConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalConvexity
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedOverlapVariance
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotRow
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedGibbs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import LeanMachineLearning.ForMathlib.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.Adjoint.Contraction

/-!
# Fluctuations of order `K / N` of the overlaps for the localized Gibbs measure

Let `B` be the ball of radius `m / (L √β)` around `m e_{k₀}` (Talagrand (4.125)), and let the load
satisfy `M ≤ m⁴ N / (L β)`. This file applies the general bounds of `LocalizedOverlapVariance.lean`
to the Hopfield model: the rows are `A (pivotRow k₀ (e i))` with independent uniform sign vectors
`e i` and a linear contraction `A` that fixes `e_{k₀}` (`A = 1` for the Hopfield model), and
the exponent is strongly concave on `B` outside an event of exponentially small probability.

## Main results

* `SpinGlasses.exists_const_measureReal_pivotRow_not_concaveOn_or_gt_le`: the event.
* `SpinGlasses.exists_const_localizedGibbs_overlap_fluctuation_le`: the mean square fluctuations of
  Lipschitz functions of one replica, of overlaps of Lipschitz maps, and of the overlap of the mean
  spins are at most `K / N`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Theorem 10.7.1. The book obtains
  such bounds in a larger region from a smart path and from the estimates (10.140)–(10.151). Here
  the strong concavity on `B` and the Efron--Stein inequality over the rows are used.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

universe v w x

/-- The law of a matrix of independent uniform signs with rows `ι` and columns `κ`. -/
scoped notation "signMatrixLaw[" ι ", " κ "]" =>
  Measure.pi fun _ : ι => Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)

/-- The smoothed Hopfield Gibbs measure conditioned on the set `B`, for the pattern matrix with
sites `ι` and rows `pivotRow k₀ (e j)`. -/
scoped notation "hopfieldLocalizedGibbs[" ι ", " β ", " h ", " B ", " k₀ "; " e "]" =>
  localizedGibbs B β (β * Fintype.card ι) h Finset.univ (fun j : ι => pivotRow k₀ (e j))

/-- The same measure for the images `A (pivotRow k₀ (e j))` of the rows under a linear map `A`. -/
scoped notation "hopfieldLocalizedGibbs[" ι ", " β ", " h ", " B ", " k₀ ", " A "; " e "]" =>
  localizedGibbs B β (β * Fintype.card ι) h Finset.univ (fun j : ι => A (pivotRow k₀ (e j)))

/-- `K exp (-x / K) ≤ 6 K⁴ / x³` for `x, K > 0`. -/
private theorem mul_exp_neg_div_le {K x : ℝ} (hK : 0 < K) (hx : 0 < x) :
    K * Real.exp (-(x / K)) ≤ 6 * K ^ 4 / x ^ 3 := by
  have h := Real.pow_div_factorial_le_exp (x / K) (by positivity) 3
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6, div_pow, div_div, div_le_iff₀ (by positivity)] at h
  calc K * x ^ 3 ≤ K * (Real.exp (x / K) * (K ^ 3 * 6)) := by gcongr
    _ = _ := by ring

/-- Strong concavity of the exponent on a ball around a multiple of `e_{k₀}` passes to the images of
the rows under a linear contraction `A` that fixes `e_{k₀}`, with the constant `min κ' (β / 2)`. -/
private theorem concaveOn_ball_map_of_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1) {c : E} (hc : A c = c)
    {N : ℝ} (hN : 0 ≤ N) (x : ι → E) (h : ℝ) {β κ' m r : ℝ}
    (hconc : ConcaveOn ℝ (Metric.closedBall (m • c) r) fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪x j, z⟫ + h)) - β * N / 2 * ‖z‖ ^ 2 + κ' * N * ‖z‖ ^ 2) :
    ConcaveOn ℝ (Metric.closedBall (m • c) r) fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪A (x j), z⟫ + h)) - β * N / 2 * ‖z‖ ^ 2 +
        min κ' (β / 2) * N * ‖z‖ ^ 2 := by
  have h1 := hconc.add_mul_norm_sq_linear_contractive (0 : E →ₗ[ℝ] E) (by simp)
    (t := 0) (δ := (κ' - min κ' (β / 2)) * N)
    (mul_nonneg (sub_nonneg.2 (min_le_left _ _)) hN)
    (mul_nonneg (sub_nonneg.2 (min_le_left _ _)) hN)
  have hAd : A.adjoint (m • c) = m • c := by
    rw [map_smul, ContinuousLinearMap.adjoint_apply_eq_self_of_apply_eq_self hA hc]
  have hmaps : Set.MapsTo A.adjoint (Metric.closedBall (m • c) r) (Metric.closedBall (m • c) r) :=
    fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      rw [show A.adjoint z - m • c = A.adjoint (z - m • c) by rw [map_sub, hAd]]
      exact (ContinuousLinearMap.norm_adjoint_apply_le_of_opNorm_le_one hA _).trans hz
  refine concaveOn_sum_log_cosh_map hA (convex_closedBall _ _) hmaps x (fun _ => h) ?_
    (h1.congr fun z _ => ?_)
  · linarith [mul_le_mul_of_nonneg_right (min_le_right κ' (β / 2)) hN]
  · ring

/-- **The event of strong concavity.** For every sufficiently large `L`, on the ball of radius
`m / (L √β)` of Theorem 4.2.2 of the book, except with probability `K / N³` the exponent plus
`κ' N ‖z‖²` is concave on the ball and `∑ j, ⟪x j, v⟫² ≤ 2 N ‖v‖²` for every `v`. The rows are
`x j = A (pivotRow k₀ (e j))` for a linear contraction `A` that fixes `e_{k₀}`, and the constants do
not depend on `A`. -/
theorem exists_const_measureReal_pivotRow_not_concaveOn_or_gt_le :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ β : ℝ, 1 < β → ∃ κ' : ℝ, 0 < κ' ∧
      ∀ h m : ℝ, 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ (ι : Type v) (κ : Type w) [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ),
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}, ‖A‖ ≤ 1 →
      A (EuclideanSpace.single k₀ 1) = EuclideanSpace.single k₀ 1 →
      signMatrixLaw[ι, κ].real
        {e | ¬ ((ConcaveOn ℝ hopfieldBall[L, β, m; k₀] fun z =>
            ∑ j, Real.log (Real.cosh (β * ⟪A (pivotRow k₀ (e j)), z⟫ + h)) -
              β * Fintype.card ι / 2 * ‖z‖ ^ 2 + κ' * Fintype.card ι * ‖z‖ ^ 2) ∧
          ∀ v, ∑ j, ⟪A (pivotRow k₀ (e j)), v⟫ ^ 2 ≤ 2 * Fintype.card ι * ‖v‖ ^ 2)} ≤
        K / Fintype.card ι ^ 3 := by
  obtain ⟨L₀, hL₀, H⟩ := exists_const_not_concaveOn_closedBall_sqrt_le.{max v w, v, w}
  refine ⟨max L₀ 819200, le_max_of_le_left hL₀, fun L hL β hβ => ?_⟩
  obtain ⟨κ', hκ', H⟩ := H β hβ
  refine ⟨min κ' (β / 2), lt_min hκ' (half_pos (zero_lt_one.trans hβ)), fun h m hh hm hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H h m hh hm hroot
  refine ⟨6 * K ^ 4 + 6 * 204800 ^ 4, by positivity, fun ι κ _ _ _ k₀ hN hM A hA hAk => ?_⟩
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hL1 : L₀ ≤ L := (le_max_left _ _).trans hL
  have hL2 : 819200 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  obtain ⟨ζ, hζ⟩ := exists_pivot_array (ι := ι) k₀
  have hM1 : (Fintype.card κ : ℝ) ≤ m ^ 4 / (L₀ * β) * Fintype.card ι :=
    hopfield_load_mono (by linarith) hL1 hβ0 hNr.le hM
  have hM2 : (Fintype.card κ : ℝ) ≤ 1 ^ 2 / 819200 * Fintype.card ι := hM.trans (by
    gcongr
    · exact (pow_le_one₀ hm.le hm1).trans_eq (one_pow 2).symm
    · exact hL2.trans (le_mul_of_one_le_right hL0.le hβ.le))
  have hball : hopfieldBall[L, β, m; k₀] ⊆ hopfieldBall[L₀, β, m; k₀] :=
    Metric.closedBall_subset_closedBall (by
      have := Real.sqrt_pos.2 hβ0
      gcongr)
  have h1 := (H (ι × κ → ℤˣ) (Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ)) ι κ k₀ ζ hζ
     hM1).trans (mul_exp_neg_div_le hK hNr)
  have h2 := measureReal_exists_sum_sq_inner_gt_le k₀ hζ one_pos le_rfl hM2
  have h2' := h2.trans ((by norm_num : _ = _).trans_le
    (mul_exp_neg_div_le (K := 204800) (by norm_num) hNr))
  have hmono : signMatrixLaw[ι, κ].real {e | ¬ ((ConcaveOn ℝ hopfieldBall[L, β, m; k₀] fun z =>
          ∑ j, Real.log (Real.cosh (β * ⟪A (pivotRow k₀ (e j)), z⟫ + h)) -
            β * Fintype.card ι / 2 * ‖z‖ ^ 2 + min κ' (β / 2) * Fintype.card ι * ‖z‖ ^ 2) ∧
        ∀ v, ∑ j, ⟪A (pivotRow k₀ (e j)), v⟫ ^ 2 ≤ 2 * Fintype.card ι * ‖v‖ ^ 2)} ≤
      signMatrixLaw[ι, κ].real {e | ¬ ((ConcaveOn ℝ hopfieldBall[L, β, m; k₀] fun z =>
          ∑ j, Real.log (Real.cosh (β * ⟪pivotRow k₀ (e j), z⟫ + h)) -
            β * Fintype.card ι / 2 * ‖z‖ ^ 2 + κ' * Fintype.card ι * ‖z‖ ^ 2) ∧
        ∀ v, ∑ j, ⟪pivotRow k₀ (e j), v⟫ ^ 2 ≤ 2 * Fintype.card ι * ‖v‖ ^ 2)} :=
    measureReal_mono fun e he hc => he ⟨concaveOn_ball_map_of_le hA hAk hNr.le _ _ hc.1,
      sum_sq_inner_map_le (by positivity) hc.2 hA⟩
  refine hmono.trans ((measureReal_pivot_rows_mem_eq k₀ hζ {x | ¬ ((ConcaveOn ℝ
          hopfieldBall[L, β, m; k₀] fun z =>
            ∑ j, Real.log (Real.cosh (β * ⟪x j, z⟫ + h)) -
              β * Fintype.card ι / 2 * ‖z‖ ^ 2 + κ' * Fintype.card ι * ‖z‖ ^ 2) ∧
          ∀ v, ∑ j, ⟪x j, v⟫ ^ 2 ≤ 2 * Fintype.card ι * ‖v‖ ^ 2)}).symm.trans_le ?_)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2').trans_eq (by ring)))
  intro ω hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_lt] at hnot
  exact hω ⟨hnot.1.subset hball (convex_closedBall _ _), fun v => (hnot.2 v).trans_eq (by ring)⟩

/-- An event of probability at most `K / N³` contributes little even with the weight `1 + 4 N`. -/
private theorem one_add_mul_mul_le {N K d ρ : ℝ} (hN : 1 ≤ N) (hd : 0 ≤ d)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ K / N ^ 3) : (1 + 4 * N) * d * ρ ≤ 5 * K * d / N ^ 2 := by
  have hN0 : 0 < N := one_pos.trans_le hN
  calc (1 + 4 * N) * d * ρ ≤ (5 * N) * d * (K / N ^ 3) := by
        gcongr
        linarith
    _ = _ := by field_simp

/-- The constant of `exists_const_localizedGibbs_overlap_fluctuation_le`, with `u = 32 / κ'` and
`c = u² rowMomentBound β h 2`, dominates the three constants that appear in the proof. -/
private theorem fluctuation_const_le {u c β K : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) (hK : 0 ≤ K) :
    0 < 2 * u + 10 * c + 4 * u * β ^ 2 + 2 * c * (16 * β ^ 2 + 8 * β ^ 4) + 2 + 5 * K ∧
      2 * u + 10 * c + 5 * K ≤
        2 * u + 10 * c + 4 * u * β ^ 2 + 2 * c * (16 * β ^ 2 + 8 * β ^ 4) + 2 + 5 * K ∧
      4 * u * β ^ 2 + 2 * c * (16 * β ^ 2 + 8 * β ^ 4) + 2 + 5 * K ≤
        2 * u + 10 * c + 4 * u * β ^ 2 + 2 * c * (16 * β ^ 2 + 8 * β ^ 4) + 2 + 5 * K := by
  have h1 : 0 ≤ 4 * u * β ^ 2 := by positivity
  have h2 : 0 ≤ 2 * c * (16 * β ^ 2 + 8 * β ^ 4) := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The error for a Lipschitz function of one replica is of order `N⁻¹`. -/
private theorem fluctuation_one_le {κ' N C K ρ A D K' : ℝ} (hκ' : 0 < κ') (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ K / N ^ 3)
    (hK' : 2 * (32 / κ') + 10 * ((32 / κ') ^ 2 * C) + 5 * K ≤ K') :
    32 / (κ' * N) * A ^ 2 + N * ((32 * A / (κ' * N)) ^ 2 * C) + (1 + 4 * N) * D ^ 2 * ρ ≤
      K' * (A ^ 2 + D ^ 2) / N := by
  have hN0 : 0 < N := one_pos.trans_le hN
  have hu : 0 ≤ 32 / κ' := by positivity
  have hc : 0 ≤ (32 / κ') ^ 2 * C := by positivity
  have h2 : 5 * K * D ^ 2 / N ^ 2 ≤ 5 * K * D ^ 2 / N := by
    gcongr
    exact le_self_pow₀ hN two_ne_zero
  refine (add_le_add_right ((one_add_mul_mul_le hN (sq_nonneg D) hρ0 hρ).trans h2) _).trans ?_
  calc _ = ((32 / κ' + (32 / κ') ^ 2 * C) * A ^ 2 + 5 * K * D ^ 2) / N := by
        field_simp
    _ ≤ _ := by
        rw [mul_add _ (A ^ 2)]
        exact div_le_div_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) hN0.le

/-- The error for the overlap of a Lipschitz map is of order `N⁻¹`. -/
private theorem fluctuation_two_le {κ' N C K ρ A D K' : ℝ} (hκ' : 0 < κ') (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ K / N ^ 3)
    (hK' : 2 * (32 / κ') + 10 * ((32 / κ') ^ 2 * C) + 5 * K ≤ K') :
    64 / (κ' * N) * A ^ 2 * D ^ 2 +
        N * ((32 / (κ' * N)) ^ 2 * (8 * A ^ 2 * D ^ 2 + 2 * A ^ 4) * C) + (1 + N) * D ^ 4 * ρ ≤
      K' * (A ^ 2 + D ^ 2) ^ 2 / N := by
  have hN0 : 0 < N := one_pos.trans_le hN
  have hu : 0 ≤ 32 / κ' := by positivity
  have hc : 0 ≤ (32 / κ') ^ 2 * C := by positivity
  have hD4 : 0 ≤ D ^ 4 := by positivity
  have h2 : 5 * K * D ^ 4 / N ^ 2 ≤ 5 * K * D ^ 4 / N := by
    gcongr
    exact le_self_pow₀ hN two_ne_zero
  have h3 : (1 + N) * D ^ 4 ≤ (1 + 4 * N) * D ^ 4 := by
    gcongr
    linarith
  refine (add_le_add_right ((mul_le_mul_of_nonneg_right h3 hρ0).trans
    ((one_add_mul_mul_le hN hD4 hρ0 hρ).trans h2)) _).trans ?_
  calc _ = ((2 * (32 / κ') + 8 * ((32 / κ') ^ 2 * C)) * (A ^ 2 * D ^ 2) +
        2 * ((32 / κ') ^ 2 * C) * (A ^ 2) ^ 2 + 5 * K * (D ^ 2) ^ 2) / N := by
        field_simp
        ring
    _ ≤ (K' * (2 * (A ^ 2 * D ^ 2)) + K' * (A ^ 2) ^ 2 + K' * (D ^ 2) ^ 2) / N := by
        have h0 : 0 ≤ K' := by linarith
        rw [mul_left_comm K' 2, ← mul_assoc 2 K']
        exact div_le_div_of_nonneg_right (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hN0.le
    _ = _ := by ring

/-- The error for the overlap of the mean spins is of order `N`. -/
private theorem fluctuation_sum_tanh_le {κ' N C K ρ β K' : ℝ} (hκ' : 0 < κ') (hN : 1 ≤ N)
    (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ K / N ^ 3)
    (hK' : 4 * (32 / κ') * β ^ 2 + 2 * ((32 / κ') ^ 2 * C) * (16 * β ^ 2 + 8 * β ^ 4) + 2 + 5 * K ≤
      K') :
    64 / (κ' * N) * (β ^ 2 * (2 * N)) * N +
        N * (2 * ((32 / (κ' * N)) ^ 2 * (8 * (β ^ 2 * (2 * N)) * N + 2 * (β ^ 2 * (2 * N)) ^ 2) *
          C) + 2) + (1 + N) * N ^ 2 * ρ ≤ K' * N := by
  have hN0 : 0 < N := one_pos.trans_le hN
  have h2 : 5 * K * N ^ 2 / N ^ 2 ≤ 5 * K * N := by
    rw [mul_div_assoc, div_self (by positivity), mul_one]
    exact le_mul_of_one_le_right (by positivity) hN
  have h3 : (1 + N) * N ^ 2 ≤ (1 + 4 * N) * N ^ 2 := by
    gcongr
    linarith
  refine (add_le_add_right ((mul_le_mul_of_nonneg_right h3 hρ0).trans
    ((one_add_mul_mul_le hN (sq_nonneg N) hρ0 hρ).trans h2)) _).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hK' hN0.le)
  field_simp
  ring

/-- **Fluctuations of order `K / N` for the localized Gibbs measure.** For every sufficiently
large `L`, for `β > 1`, `h ≥ 0` and the positive root `m = tanh (β m + h)` there is `K` with the
following property. Let `N ≥ 1` and `M ≤ m⁴ N / (L β)`, let `B` be the ball of radius `m / (L √β)`
around `m e_{k₀}`, and let `⟨·⟩` be the average for the smoothed Gibbs measure conditioned on `B`.
The rows are `x j = A (pivotRow k₀ (e j))` for a linear contraction `A` that fixes `e_{k₀}`, and `K`
does not depend on `A`. The distances to the total means satisfy:
* `𝔼 ⟨(F - 𝔼 ⟨F⟩)²⟩ ≤ K (a² + D²) / N` if `F` is `a`-Lipschitz and `|F| ≤ D` on `B`,
* `𝔼 ⟨(⟪T z¹, T z²⟫ - 𝔼 ⟨⟪T z¹, T z²⟫⟩)²⟩ ≤ K (a² + D²)² / N` for two replicas, if `T` is
  `a`-Lipschitz and `‖T‖ ≤ D` on `B`,
* the bound `K N` for the overlap `∑ j, tanh (β ⟪x j, z¹⟫ + h) tanh (β ⟪x j, z²⟫ + h)` of the mean
  spins, that is `K / N` after division of the overlap by `N`. -/
theorem exists_const_localizedGibbs_overlap_fluctuation_le :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ β : ℝ, 1 < β → ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ (ι : Type v) (κ : Type w) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (k₀ : κ),
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}, ‖A‖ ≤ 1 →
      A (EuclideanSpace.single k₀ 1) = EuclideanSpace.single k₀ 1 →
      (∀ (F : EuclideanSpace ℝ κ → ℝ) (a D : ℝ), Continuous F → 0 ≤ a →
        (∀ y ∈ hopfieldBall[L, β, m; k₀], ∀ z ∈ hopfieldBall[L, β, m; k₀],
          |F y - F z| ≤ a * ‖y - z‖) → (∀ z ∈ hopfieldBall[L, β, m; k₀], |F z| ≤ D) →
        ∫ e, ∫ z, (F z - ∫ e', ∫ z, F z
              ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e']
              ∂signMatrixLaw[ι, κ]) ^ 2
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e]
            ∂signMatrixLaw[ι, κ] ≤ K * (a ^ 2 + D ^ 2) / Fintype.card ι) ∧
      (∀ (H : Type x) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (T : EuclideanSpace ℝ κ → H) (a D : ℝ), Continuous T → 0 ≤ a →
        (∀ y ∈ hopfieldBall[L, β, m; k₀], ∀ z ∈ hopfieldBall[L, β, m; k₀],
          ‖T y - T z‖ ≤ a * ‖y - z‖) → (∀ z ∈ hopfieldBall[L, β, m; k₀], ‖T z‖ ≤ D) →
        ∫ e, ∫ p, (⟪T p.1, T p.2⟫ - ∫ e', ∫ p, ⟪T p.1, T p.2⟫
              ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e'].prod
                hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e']
              ∂signMatrixLaw[ι, κ]) ^ 2
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e].prod
              hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e]
            ∂signMatrixLaw[ι, κ] ≤ K * (a ^ 2 + D ^ 2) ^ 2 / Fintype.card ι) ∧
      ∫ e, ∫ p, (∑ j, Real.tanh (β * ⟪A (pivotRow k₀ (e j)), p.1⟫ + h) *
              Real.tanh (β * ⟪A (pivotRow k₀ (e j)), p.2⟫ + h) -
            ∫ e', ∫ p, ∑ j, Real.tanh (β * ⟪A (pivotRow k₀ (e' j)), p.1⟫ + h) *
              Real.tanh (β * ⟪A (pivotRow k₀ (e' j)), p.2⟫ + h)
              ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e'].prod
                hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e']
              ∂signMatrixLaw[ι, κ]) ^ 2
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e].prod
              hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e]
            ∂signMatrixLaw[ι, κ] ≤ K * Fintype.card ι := by
  obtain ⟨L₀, hL₀, H⟩ := exists_const_measureReal_pivotRow_not_concaveOn_or_gt_le.{v, w}
  refine ⟨L₀, hL₀, fun L hL β hβ h m hh hm hroot => ?_⟩
  obtain ⟨κ', hκ', H⟩ := H L hL β hβ
  replace hL := hL₀.trans hL
  obtain ⟨K, hK, H⟩ := H h m hh hm hroot
  have hC := rowMomentBound_pos β h 2
  obtain ⟨hK'0, hK'1, hK'2⟩ := fluctuation_const_le (u := 32 / κ') (β := β)
    (c := (32 / κ') ^ 2 * rowMomentBound β h 2) (by positivity) (by positivity) hK.le
  refine ⟨_, hK'0, fun ι κ _ _ _ _ k₀ hN hM A hA hAk => ?_⟩
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 hN
  have hNr : (0 : ℝ) < Fintype.card ι := one_pos.trans_le hN1
  have hp := H ι κ k₀ hN hM hA hAk
  have hr := integral_exp_inner_map_pivotRow_le k₀ hA
  have hB : IsCompact hopfieldBall[L, β, m; k₀] := isCompact_closedBall _ _
  have hB0 : volume hopfieldBall[L, β, m; k₀] ≠ 0 :=
    (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
  have hBR : ∀ z ∈ hopfieldBall[L, β, m; k₀], ‖z‖ ≤ 2 := fun z hz =>
    norm_le_two_of_mem_hopfieldBall hL hβ.le hm.le (hroot ▸ (Real.tanh_lt_one _).le) hz
  have hκN : 0 < κ' * Fintype.card ι := by positivity
  have hp1 : signMatrixLaw[ι, κ].real {e | ¬ ConcaveOn ℝ hopfieldBall[L, β, m; k₀] fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪A (pivotRow k₀ (e j)), z⟫ + h)) -
        β * Fintype.card ι / 2 * ‖z‖ ^ 2 + κ' * Fintype.card ι * ‖z‖ ^ 2} ≤
      K / Fintype.card ι ^ 3 := by
    refine le_trans (measureReal_mono ?_) hp
    exact fun e he hc => he hc.1
  refine ⟨fun F a D hF ha hlip hD => ?_, fun H _ _ _ T a D hT ha hlip hD => ?_, ?_⟩
  · exact (integral_integral_sq_sub_mean_localizedGibbs_le hr hB hB0 hBR hκN hF ha hlip hD).trans
      (fluctuation_one_le hκ' hN1 hC.le hK.le measureReal_nonneg hp1 hK'1)
  · exact (integral_integral_sq_inner_sub_mean_localizedGibbs_le hr hB hB0 hBR hκN hT ha hlip
      hD).trans (fluctuation_two_le hκ' hN1 hC.le hK.le measureReal_nonneg hp1 hK'1)
  · exact (integral_integral_sq_sum_tanh_sub_mean_localizedGibbs_le hr hB hB0 hBR hκN
      (by positivity)).trans (fluctuation_sum_tanh_le hκ' hN1 hK.le measureReal_nonneg hp hK'2)

end SpinGlasses
