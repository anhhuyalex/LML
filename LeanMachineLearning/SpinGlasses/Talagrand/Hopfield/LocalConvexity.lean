/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TwentyFivePowExp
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
  have h25 := Real.twentyFive_pow_le_exp M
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

/-- **The operator bound over all rows at load `M ≤ N a²` (A.55)--(A.56).** Let `ζ : ι × κ → Ω → ℤˣ`
have the first pattern `k₀` identically one and the other entries independent uniform signs, with
rows `η i ω = (ζ (i, k))ₖ`. For `0 < a ≤ 1` and `M ≤ N a²`,
`‖∑ i, (η i ⊗ η i - id)‖ ≤ 1280 N a` fails with probability at most `4 exp (-6 N a²)`. -/
theorem measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_load {Ω ι κ : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ]
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hload : (Fintype.card κ : ℝ) ≤ Fintype.card ι * a ^ 2) :
    P.real {ω | 1280 * (Fintype.card ι * a) < ‖∑ i,
        ((innerSL ℝ (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)).smulRight
          (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))‖} ≤
      4 * Real.exp (-(6 * (Fintype.card ι * a ^ 2))) := by
  have h := measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_pivot k₀ hpiv hind hlaw
    Finset.univ (160 * (Fintype.card ι * a))
  rw [Finset.card_univ, show (8 : ℝ) * (160 * ((Fintype.card ι : ℝ) * a)) =
    1280 * ((Fintype.card ι : ℝ) * a) by ring] at h
  refine h.trans ?_
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hmin : 10 * (N * a ^ 2) ≤ min ((160 * (N * a)) ^ 2 / (1600 * N)) ((160 * (N * a)) / 16) := by
    refine le_min ?_ ?_
    · rcases hN0.eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hN0 hN0) (sq_nonneg a)]
    · nlinarith [mul_nonneg hN0 ha0.le, mul_nonneg hN0 (sub_nonneg.2 ha1), mul_nonneg
        (mul_nonneg hN0 ha0.le) (sub_nonneg.2 ha1)]
  have h25 := Real.twentyFive_pow_le_exp (Fintype.card κ)
  calc 4 * 25 ^ Fintype.card κ * Real.exp (-min ((160 * (N * a)) ^ 2 / (1600 * N))
          ((160 * (N * a)) / 16))
      ≤ 4 * Real.exp (4 * (N * a ^ 2)) * Real.exp (-(10 * (N * a ^ 2))) := by
        gcongr
        exact h25.trans (Real.exp_le_exp.2 (by linarith))
    _ = 4 * Real.exp (-(6 * (N * a ^ 2))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **The operator bound over all rows at load `M ≤ B N`, `B ≥ 1` (A.55)--(A.56).** With the
patterns of `measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_load`,
`‖∑ i, (η i ⊗ η i - id)‖ ≤ 1280 B N` fails with probability at most `4 exp (-6 B N)`. -/
theorem measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_load_of_one_le {Ω ι κ : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ]
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {B : ℝ} (hB : 1 ≤ B) (hload : (Fintype.card κ : ℝ) ≤ B * Fintype.card ι) :
    P.real {ω | 1280 * (B * Fintype.card ι) < ‖∑ i,
        ((innerSL ℝ (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)).smulRight
          (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))‖} ≤
      4 * Real.exp (-(6 * (B * Fintype.card ι))) := by
  have h := measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_pivot k₀ hpiv hind hlaw
    Finset.univ (160 * (B * Fintype.card ι))
  rw [Finset.card_univ, ← mul_assoc, show (8 : ℝ) * 160 = 1280 by norm_num] at h
  refine h.trans ?_
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hmin : 10 * (B * N) ≤ min ((160 * (B * N)) ^ 2 / (1600 * N)) ((160 * (B * N)) / 16) := by
    refine le_min ?_ (by linarith [mul_nonneg (zero_le_one.trans hB) hN0])
    rcases hN0.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · rw [le_div_iff₀ (by positivity)]
      have h1 : 0 ≤ N * N * (B * (B - 1)) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      nlinarith [mul_nonneg (mul_nonneg hN0 hN0) (by linarith : (0 : ℝ) ≤ B)]
  have h25 := Real.twentyFive_pow_le_exp (Fintype.card κ)
  calc _ ≤ 4 * Real.exp (4 * (B * N)) * Real.exp (-(10 * (B * N))) := by
        gcongr
        exact h25.trans (Real.exp_le_exp.2 (by linarith))
    _ = 4 * Real.exp (-(6 * (B * N))) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- **The full-array bound (A.56).** Let `ζ : ι × κ → Ω → ℤˣ` have the first pattern `k₀`
identically one and the other entries independent uniform signs, with rows `η i ω = (ζ (i, k))ₖ`.
If `0 < ρ ≤ 1` and `M ≤ ρ ^ 2 N / 819200` (`N = |ι|`, `M = |κ|`), then
`∑ i, ⟪η i, v⟫ ^ 2 ≤ N (1 + ρ) ‖v‖ ^ 2` fails for some `v` with probability at most
`K exp (-N / K)`, `K = 204800 / ρ ^ 2`. -/
theorem measureReal_exists_sum_sq_inner_gt_le {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hload : (Fintype.card κ : ℝ) ≤ ρ ^ 2 / 819200 * Fintype.card ι) :
    P.real {ω | ∃ v : EuclideanSpace ℝ κ, Fintype.card ι * (1 + ρ) * ‖v‖ ^ 2 <
        ∑ i, ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), v⟫ ^ 2} ≤
      204800 / ρ ^ 2 * Real.exp (-((Fintype.card ι : ℝ) * ρ ^ 2 / 204800)) := by
  have hpiv_bound := measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_pivot k₀ hpiv hind hlaw
    Finset.univ ((Fintype.card ι : ℝ) * ρ / 8)
  rw [Finset.card_univ] at hpiv_bound
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (hpiv_bound.trans (failure_bound_le (Fintype.card κ) hρ0 hρ1 (Nat.cast_nonneg _) hload))
  rintro ω ⟨v, hv⟩
  by_contra hnot
  rw [Set.mem_ofPred_eq, not_lt] at hnot
  have := sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le
    (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) Finset.univ
    (t := (Fintype.card ι : ℝ) * ρ) (by linarith) v
  rw [Finset.card_univ] at this
  linarith

/-- **Uniform bound on the magnetization norm at load `M ≤ B N`, `B ≥ 1`.**
`‖N⁻¹ ∑ i, σ i • η i‖² ≤ 1281 B` for every spin configuration `σ` except on an event of
probability at most `4 exp (-6 B N)`. -/
theorem measureReal_exists_norm_sq_magnetization_gt_le_of_load {Ω ι κ : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ]
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {B : ℝ} (hB : 1 ≤ B) (hload : (Fintype.card κ : ℝ) ≤ B * Fintype.card ι) :
    P.real {ω | ∃ σ : ι → ℤˣ, 1281 * B <
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
          (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)‖ ^ 2} ≤
      4 * Real.exp (-(6 * (B * Fintype.card ι))) := by
  have hbound := measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_load_of_one_le k₀ hpiv hind hlaw
    hB hload
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hbound
  intro ω ⟨σ, hσ⟩
  by_contra hnot
  rw [Set.mem_ofPred_eq, not_lt] at hnot
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hN0 | hNpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hN0
    simp at hσ
    linarith
  · have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hNpos
    have hrow : ∀ v : EuclideanSpace ℝ κ,
        ∑ i, ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), v⟫ ^ 2 ≤
          (1281 * B * Fintype.card ι) * ‖v‖ ^ 2 := fun v => by
      have h1 := sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le
        (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))
        Finset.univ hnot v
      rw [Finset.card_univ] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      nlinarith
    have hc : ∑ i : ι, ((Fintype.card ι : ℝ)⁻¹ * ((σ i : ℤ) : ℝ)) ^ 2 ≤
        (Fintype.card ι : ℝ)⁻¹ := by
      have h1 : ∀ i : ι, ((Fintype.card ι : ℝ)⁻¹ * ((σ i : ℤ) : ℝ)) ^ 2 =
          ((Fintype.card ι : ℝ)⁻¹) ^ 2 := fun i => by
        rw [mul_pow, Int.units_cast_sq, mul_one]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
      rw [mul_left_comm, mul_inv_cancel₀ hNr.ne', mul_one]
    have key := norm_sum_smul_sq_le_of_sum_sq_inner_le
      (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))
      (fun i => (Fintype.card ι : ℝ)⁻¹ * ((σ i : ℤ) : ℝ)) (by positivity) hc hrow
    have hvec : (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
        (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ) =
        ∑ i, ((Fintype.card ι : ℝ)⁻¹ * ((σ i : ℤ) : ℝ)) •
          (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => smul_smul _ _ _
    have hBA : (Fintype.card ι : ℝ)⁻¹ * (1281 * B * Fintype.card ι) = 1281 * B := by field_simp
    rw [← hvec, hBA] at key
    exact hσ.not_ge key

/-- **Uniform bound on the magnetization norm (used for Proposition 4.5.12).** For
`M ≤ N`,
`‖N⁻¹ ∑ i, σ i • η i‖² ≤ 1281` for every spin configuration `σ` except on an event of
probability at most `4 exp (-6 N)`. -/
theorem measureReal_exists_norm_sq_magnetization_gt_le {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hload : Fintype.card κ ≤ Fintype.card ι) :
    P.real {ω | ∃ σ : ι → ℤˣ, 1281 <
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
          (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)‖ ^ 2} ≤
      4 * Real.exp (-(6 * Fintype.card ι)) := by
  simpa using measureReal_exists_norm_sq_magnetization_gt_le_of_load k₀ hpiv hind hlaw le_rfl
    (by simpa using (Nat.cast_le (α := ℝ)).2 hload)

/-- **Theorem 4.2.4 (probability).** Let `ζ : ι × κ → Ω → ℤˣ` have the first pattern `k₀`
identically one and the other entries independent uniform signs, with rows
`η i ω = (ζ (i, k))ₖ`. If `0 < β < 1` and `M ≤ (1 - β) ^ 2 N / 819200` (`N = |ι|`, `M = |κ|`),
then `z ↦ ψ z + (β (1 - β) ^ 2 / 2) N ‖z‖ ^ 2` fails to be concave on `EuclideanSpace ℝ κ` with
probability at most `K exp (-N / K)`, where `K = 204800 / (1 - β) ^ 2` depends only on `β`. -/
theorem measureReal_not_concaveOn_univ_le_of_beta_lt_one {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (h : ι → ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hload : (Fintype.card κ : ℝ) ≤ (1 - β) ^ 2 / 819200 * Fintype.card ι) :
    P.real {ω | ¬ ConcaveOn ℝ univ fun z : EuclideanSpace ℝ κ =>
        ∑ i, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
            EuclideanSpace ℝ κ), z⟫ + h i)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
          β * (1 - β) ^ 2 / 2 * Fintype.card ι * ‖z‖ ^ 2} ≤
      204800 / (1 - β) ^ 2 * Real.exp (-((Fintype.card ι : ℝ) * (1 - β) ^ 2 / 204800)) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (measureReal_exists_sum_sq_inner_gt_le k₀ hpiv hind hlaw (ρ := 1 - β) (by linarith)
      (by linarith) hload)
  intro ω hω
  by_contra hnot
  rw [Set.mem_ofPred_eq, not_exists] at hnot
  refine hω (concaveOn_univ_sum_log_cosh_sub_add_sq_norm_of_sum_sq_inner_le
    (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) h
    (ρ := 1 - β) (κ := β * (1 - β) ^ 2 / 2) (fun v => not_lt.1 (hnot v)) ?_)
  have : β * (1 - β * (1 + (1 - β))) = β * (1 - β) ^ 2 := by ring
  linarith

end SpinGlasses
