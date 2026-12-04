/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.Curvature
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration

/-!
# Concavity of the Hopfield smoothed log-weight

Talagrand, Section 4.2, Theorem 4.2.4. For patterns `η : ι → E` write
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h i) - (β N / 2) ‖z‖ ^ 2` with `N = |ι|` (the exponent (4.34)).

* `SpinGlasses.concaveOn_univ_sum_log_cosh_sub_add_sq_norm_of_sum_sq_inner_le`: if
  `∑ i, ⟪η i, v⟫ ^ 2 ≤ N (1 + ρ) ‖v‖ ^ 2` for all `v` and `2 κ ≤ β (1 - β (1 + ρ))`, then
  `ψ + κ N ‖·‖ ^ 2` is concave on the whole space.
* `SpinGlasses.measureReal_not_concaveOn_univ_le_of_beta_lt_one`: for independent uniform sign
  patterns with the first pattern equal to one, `0 < β < 1` and `M ≤ (1 - β) ^ 2 N / 819200`,
  `ψ + (β (1 - β) ^ 2 / 2) N ‖·‖ ^ 2` fails to be concave with probability at most
  `K exp (-N / K)`, `K = 204800 / (1 - β) ^ 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace SpinGlasses

/-- **Global concavity from a bound on the quadratic form of the patterns** (Theorem 4.2.4, the
deterministic part). -/
theorem concaveOn_univ_sum_log_cosh_sub_add_sq_norm_of_sum_sq_inner_le
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] (η : ι → E)
    (h : ι → ℝ) {β ρ κ : ℝ}
    (hgood : ∀ v : E, ∑ i, ⟪η i, v⟫ ^ 2 ≤ Fintype.card ι * (1 + ρ) * ‖v‖ ^ 2)
    (hκ : 2 * κ ≤ β * (1 - β * (1 + ρ))) :
    ConcaveOn ℝ univ fun z : E => ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
      β * Fintype.card ι / 2 * ‖z‖ ^ 2 + κ * Fintype.card ι * ‖z‖ ^ 2 := by
  have hN : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have key := concaveOn_sum_log_cosh_sub_sq_norm η β (Fintype.card ι * (β - 2 * κ)) h
    convex_univ (fun z _ v => by
      calc ∑ i, β ^ 2 * ⟪η i, v⟫ ^ 2 * (1 - Real.tanh (β * ⟪η i, z⟫ + h i) ^ 2)
          ≤ ∑ i, β ^ 2 * ⟪η i, v⟫ ^ 2 := Finset.sum_le_sum fun i _ => by
            have := sq_nonneg (Real.tanh (β * ⟪η i, z⟫ + h i))
            have h2 : 0 ≤ β ^ 2 * ⟪η i, v⟫ ^ 2 := by positivity
            nlinarith
        _ = β ^ 2 * ∑ i, ⟪η i, v⟫ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ β ^ 2 * (Fintype.card ι * (1 + ρ) * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hgood v) (sq_nonneg β)
        _ ≤ Fintype.card ι * (β - 2 * κ) * ‖v‖ ^ 2 := by
            have : 0 ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by positivity
            nlinarith)
  convert key using 2 with z
  ring

/-- Arithmetic of the failure bound in Theorem 4.2.4: with `s = N ρ / 8` and `M ≤ ρ² N / 819200`,
`4 * 25 ^ M * exp (-min (s² / (1600 N)) (s / 16)) ≤ (204800 / ρ²) exp (-N ρ² / 204800)`. -/
private theorem failure_bound_le {ρ N : ℝ} (M : ℕ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hN : 0 ≤ N)
    (hM : (M : ℝ) ≤ ρ ^ 2 / 819200 * N) :
    4 * 25 ^ M * Real.exp (-min ((N * ρ / 8) ^ 2 / (1600 * N)) ((N * ρ / 8) / 16)) ≤
      204800 / ρ ^ 2 * Real.exp (-(N * ρ ^ 2 / 204800)) := by
  have hx : 0 ≤ N * ρ ^ 2 := by positivity
  have hmin : N * ρ ^ 2 / 102400 ≤ min ((N * ρ / 8) ^ 2 / (1600 * N)) ((N * ρ / 8) / 16) := by
    refine le_min ?_ ?_
    · rcases hN.eq_or_lt with h0 | hpos
      · subst h0; simp
      · rw [le_div_iff₀ (by positivity)]
        have : (N * ρ / 8) ^ 2 = N * ρ ^ 2 / 102400 * (1600 * N) := by ring
        rw [this]
    · have : N * ρ ^ 2 ≤ N * ρ := by
        nlinarith [mul_nonneg hN hρ0.le, mul_nonneg hN (sub_nonneg.2 hρ1)]
      nlinarith
  have h25 : (25 : ℝ) ^ M ≤ Real.exp (4 * M) := by
    have h4 : (25 : ℝ) ≤ Real.exp 4 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 4]
    calc (25 : ℝ) ^ M ≤ Real.exp 4 ^ M := pow_le_pow_left₀ (by norm_num) h4 M
      _ = Real.exp (4 * M) := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp : Real.exp (-min ((N * ρ / 8) ^ 2 / (1600 * N)) ((N * ρ / 8) / 16)) ≤
      Real.exp (-(N * ρ ^ 2 / 102400)) := Real.exp_le_exp.2 (by linarith)
  have hM4 : (4 : ℝ) * M ≤ N * ρ ^ 2 / 204800 := by nlinarith
  calc 4 * 25 ^ M * Real.exp (-min ((N * ρ / 8) ^ 2 / (1600 * N)) ((N * ρ / 8) / 16))
      ≤ 4 * Real.exp (N * ρ ^ 2 / 204800) * Real.exp (-(N * ρ ^ 2 / 102400)) := by
        gcongr
        exact h25.trans (Real.exp_le_exp.2 hM4)
    _ = 4 * Real.exp (-(N * ρ ^ 2 / 204800)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 204800 / ρ ^ 2 * Real.exp (-(N * ρ ^ 2 / 204800)) := by
        gcongr
        rw [le_div_iff₀ (by positivity)]
        nlinarith

/-- **Theorem 4.2.4 (probability).** Let `ζ : ι × κ → Ω → ℤˣ` have the first pattern `k₀`
identically one and the other entries independent uniform signs, with rows
`η i ω = (ζ (i, k))ₖ`. If `0 < β < 1` and `M ≤ (1 - β) ^ 2 N / 819200` (`N = |ι|`, `M = |κ|`),
then `z ↦ ψ z + (β (1 - β) ^ 2 / 2) N ‖z‖ ^ 2` fails to be concave on `EuclideanSpace ℝ κ` with
probability at most `K exp (-N / K)`, where `K = 204800 / (1 - β) ^ 2` depends only on `β`. -/
theorem measureReal_not_concaveOn_univ_le_of_beta_lt_one {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (h : ι → ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hload : (Fintype.card κ : ℝ) ≤ (1 - β) ^ 2 / 819200 * Fintype.card ι) :
    P.real {ω | ¬ ConcaveOn ℝ univ fun z : EuclideanSpace ℝ κ =>
        ∑ i, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
            EuclideanSpace ℝ κ), z⟫ + h i)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
          β * (1 - β) ^ 2 / 2 * Fintype.card ι * ‖z‖ ^ 2} ≤
      204800 / (1 - β) ^ 2 * Real.exp (-((Fintype.card ι : ℝ) * (1 - β) ^ 2 / 204800)) := by
  classical
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  set ρ : ℝ := 1 - β with hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hpiv_bound := measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_pivot k₀ hpiv hind hlaw
    Finset.univ (N * ρ / 8)
  rw [Finset.card_univ] at hpiv_bound
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (hpiv_bound.trans (failure_bound_le (Fintype.card κ) hρ0 hρ1 (Nat.cast_nonneg _) hload))
  intro ω hω
  by_contra hnot
  rw [Set.mem_ofPred_eq, not_lt] at hnot
  set η : ι → EuclideanSpace ℝ κ := fun i => WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ)
    with hη
  set T : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ := ∑ i ∈ Finset.univ,
    ((innerSL ℝ (η i)).smulRight (η i) - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) with hT
  refine hω (concaveOn_univ_sum_log_cosh_sub_add_sq_norm_of_sum_sq_inner_le η h
    (ρ := ρ) (κ := β * ρ ^ 2 / 2) (fun v => ?_) ?_)
  · have hq : ⟪v, T v⟫ = ∑ i, ⟪η i, v⟫ ^ 2 - N * ‖v‖ ^ 2 := by
      rw [hT, ProbabilityTheory.inner_apply_sum_rankOne_sub η
        (fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) Finset.univ v]
      simp [Finset.sum_sub_distrib, hN]
    have h1 : ⟪v, T v⟫ ≤ ‖T‖ * ‖v‖ ^ 2 :=
      calc ⟪v, T v⟫ ≤ ‖v‖ * ‖T v‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := by gcongr; exact T.le_opNorm v
        _ = ‖T‖ * ‖v‖ ^ 2 := by ring
    have h2 : ‖T‖ * ‖v‖ ^ 2 ≤ N * ρ * ‖v‖ ^ 2 := by
      gcongr; linarith
    nlinarith
  · have : β * (1 - β * (1 + ρ)) = β * ρ ^ 2 := by rw [hρ]; ring
    linarith

end SpinGlasses
