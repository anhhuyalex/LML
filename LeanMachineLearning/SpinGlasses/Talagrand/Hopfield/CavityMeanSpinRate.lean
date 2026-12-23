/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityMeanSpin

/-!
# The mean of one spin for the localized Gibbs measure, with error `K / N`

Let the load satisfy `M ≤ m⁴ N / (L β)`. The mean square fluctuations of the overlaps are at most
`K / N` and the fourth moments of the magnetizations are at most `K / N²`. So the general estimate
of `CavityMeanSpin.lean` has an error of order `K / N`. The means of the overlaps without one row
are replaced by the means with all rows, which costs `K / N` as well.

## Main results

* `SpinGlasses.exists_const_abs_localizedGibbs_erase_mean_sub_le`: the removal of one row.
* `SpinGlasses.exists_const_abs_integral_localizedGibbs_tanh_pow_sub_le_div`: the mean of the spin
  and of its square.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 10.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v

/-- The mean of `Δ` is at most `(K + 1) / N` if the mean of `Δ²` is at most `K / N²`. -/
private theorem abs_integral_le_div_of_integral_sq_le {X : Type*} [MeasurableSpace X] [Finite X]
    [MeasurableSingletonClass X] {P : Measure X} [IsProbabilityMeasure P] {Δ : X → ℝ} {K N : ℝ}
    (hK : 0 ≤ K) (hN : 0 < N) (h : ∫ x, Δ x ^ 2 ∂P ≤ K / N ^ 2) :
    |∫ x, Δ x ∂P| ≤ (K + 1) / N := by
  refine abs_le_of_sq_le_sq (((pow_integral_le_integral_pow_of_even even_two .of_finite).trans
    h).trans ?_) (by positivity)
  rw [div_pow]
  gcongr
  nlinarith

/-- **The removal of one row changes the means by `K / N`.** Let `β > 1`, `h ≥ 0`, let
`m = tanh (β m + h)` be the positive root and `M ≤ m⁴ N / (L β)`. For the localized Gibbs measure on
the ball of the localization theorem, `𝔼 ⟨z k₀⟩` and `𝔼 ‖⟨T z⟩‖²`, where `T` removes the coordinate
`k₀`, change by at most `K / N` if the row of one site is removed. -/
theorem exists_const_abs_localizedGibbs_erase_mean_sub_le :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ β : ℝ, 1 < β → ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ (ι : Type u) (κ : Type v) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (k₀ : κ),
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι → ∀ i : ι,
      |∫ e, ∫ z, z k₀ ∂localizedGibbs hopfieldBall[L, β, m; k₀] β (β * Fintype.card ι) h
            (Finset.univ.erase i) (fun l => pivotRow k₀ (e l)) ∂signMatrixLaw[ι, κ] -
          ∫ e, ∫ z, z k₀ ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]
            ∂signMatrixLaw[ι, κ]| ≤ K / Fintype.card ι ∧
      |∫ e, ‖∫ z, offPivotProj k₀ z ∂localizedGibbs hopfieldBall[L, β, m; k₀] β
            (β * Fintype.card ι) h (Finset.univ.erase i) (fun l => pivotRow k₀ (e l))‖ ^ 2
            ∂signMatrixLaw[ι, κ] -
          ∫ e, ‖∫ z, offPivotProj k₀ z
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]‖ ^ 2
            ∂signMatrixLaw[ι, κ]| ≤ K / Fintype.card ι := by
  obtain ⟨L₀, hL₀, H⟩ := exists_const_measureReal_pivotRow_not_concaveOn_or_gt_le.{u, v}
  refine ⟨L₀, hL₀, fun L hL β hβ h m hh hm hroot => ?_⟩
  obtain ⟨κ', hκ', H⟩ := H L hL β hβ
  obtain ⟨K, hK, H⟩ := H h m hh hm hroot
  have hC := rowMomentBound_pos β h 2
  set C := rowMomentBound β h 2
  refine ⟨(32 / κ') ^ 2 * 34 * C + 16 * K + 1, by positivity, fun ι κ _ _ _ _ k₀ hN hM i => ?_⟩
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 hN
  have hNr : (0 : ℝ) < Fintype.card ι := one_pos.trans_le hN1
  have hr := integral_exp_inner_pivotRow_le (κ := κ) k₀
  have hB : IsCompact hopfieldBall[L, β, m; k₀] := isCompact_closedBall _ _
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hB0 : volume hopfieldBall[L, β, m; k₀] ≠ 0 :=
    (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
  have hBR : ∀ z ∈ hopfieldBall[L, β, m; k₀], ‖z‖ ≤ 2 := fun z hz =>
    norm_le_two_of_mem_hopfieldBall hL1 hβ.le hm.le (hroot ▸ (Real.tanh_lt_one _).le) hz
  have hκN : 0 < κ' * Fintype.card ι := by positivity
  have hp1 : signMatrixLaw[ι, κ].real {e | ¬ ConcaveOn ℝ hopfieldBall[L, β, m; k₀] fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪pivotRow k₀ (e j), z⟫ + h)) -
        β * Fintype.card ι / 2 * ‖z‖ ^ 2 + κ' * Fintype.card ι * ‖z‖ ^ 2} ≤
      K / Fintype.card ι ^ 3 := by
    refine le_trans (measureReal_mono ?_) (H ι κ k₀ hN hM)
    exact fun e he hc => he hc.1
  have hK3 : K / (Fintype.card ι : ℝ) ^ 3 ≤ K / Fintype.card ι ^ 2 := by
    exact div_le_div_of_nonneg_left hK.le (by positivity) (pow_le_pow_right₀ hN1 (by norm_num))
  have hnum : (32 / (κ' * Fintype.card ι)) ^ 2 = (32 / κ') ^ 2 / Fintype.card ι ^ 2 := by
    rw [← div_div, div_pow]
  constructor
  · rw [abs_sub_comm, ← integral_sub .of_finite .of_finite]
    refine abs_integral_le_div_of_integral_sq_le (by positivity) hNr ?_
    refine (integral_sq_localizedGibbs_univ_sub_erase_le (a := β * Fintype.card ι) (β := β)
      (h := h) hr hB hB0 hBR hκN (F := fun z => z k₀) (A := 1) (D := 2) (by fun_prop) zero_le_one
      (fun y _ z _ => by simpa using PiLp.norm_apply_le (y - z) k₀)
      (fun z hz => (PiLp.norm_apply_le z k₀).trans (hBR z hz)) i).trans ?_
    calc _ ≤ (32 / κ') ^ 2 / Fintype.card ι ^ 2 * C + (2 * 2) ^ 2 * (K / Fintype.card ι ^ 2) := by
          rw [mul_one, hnum]
          gcongr
          exact hp1.trans hK3
      _ = ((32 / κ') ^ 2 * C + 16 * K) / Fintype.card ι ^ 2 := by ring
      _ ≤ _ := by
          gcongr
          nlinarith [show 0 ≤ (32 / κ') ^ 2 by positivity]
  · rw [abs_sub_comm, ← integral_sub .of_finite .of_finite]
    refine abs_integral_le_div_of_integral_sq_le (by positivity) hNr ?_
    refine (integral_sq_norm_sq_localizedGibbs_univ_sub_erase_le (a := β * Fintype.card ι) (β := β)
      (h := h) hr hB hB0 hBR hκN (T := offPivotProj k₀) (A := 1) (D := 2)
      (offPivotProj k₀).continuous_of_finiteDimensional zero_le_one
      (fun y _ z _ => by
        rw [← map_sub, one_mul]
        exact norm_offPivotProj_le k₀ _)
      (fun z hz => (norm_offPivotProj_le k₀ z).trans (hBR z hz)) i).trans ?_
    calc _ ≤ (32 / κ') ^ 2 / Fintype.card ι ^ 2 * 34 * C +
          (2 ^ 2) ^ 2 * (K / Fintype.card ι ^ 2) := by
          rw [hnum]
          gcongr
          · norm_num
          · exact hp1.trans hK3
      _ = _ := by ring

/-- A fourth moment in terms of the fourth moment around a constant. -/
private theorem integral_integral_pow_four_le {X Y : Type*} [MeasurableSpace X] [Finite X]
    [MeasurableSingletonClass X] {P : Measure X} [IsProbabilityMeasure P] [MeasurableSpace Y]
    {G : X → Measure Y} [∀ x, IsProbabilityMeasure (G x)] {f : Y → ℝ}
    (hf : ∀ x, MemLp f 4 (G x)) (c : ℝ) :
    ∫ x, ∫ y, f y ^ 4 ∂G x ∂P ≤ 8 * ∫ x, ∫ y, (f y - c) ^ 4 ∂G x ∂P + 8 * c ^ 4 := by
  have h1 (x : X) : ∫ y, f y ^ 4 ∂G x ≤ 8 * ∫ y, (f y - c) ^ 4 ∂G x + 8 * c ^ 4 := by
    have hpow {g : Y → ℝ} (hg : MemLp g 4 (G x)) : Integrable (fun y => g y ^ 4) (G x) := by
      have h := MemLp.integrable_norm_pow (p := 4) (by exact_mod_cast hg) four_ne_zero
      simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using h
    have i1 := hpow (hf x)
    have i2 : Integrable (fun y => (f y - c) ^ 4) (G x) := hpow ((hf x).sub (memLp_const c))
    have h2 := integral_mono i1 ((i2.const_mul 8).add (integrable_const (8 * c ^ 4))) fun y => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (f y - c - c), sq_nonneg ((f y - c) ^ 2 - c ^ 2),
        sq_nonneg ((f y - c - c) * (f y - c + c)), sq_nonneg ((f y - c - c) ^ 2),
        mul_nonneg (sq_nonneg (f y - c - c)) (sq_nonneg (f y - c + c)),
        mul_nonneg (sq_nonneg (f y - c - c)) (add_nonneg (sq_nonneg (f y - c)) (sq_nonneg c))]
    rw [integral_add' (i2.const_mul 8) (integrable_const _), integral_const_mul] at h2
    simpa using h2
  refine (integral_mono .of_finite .of_finite h1).trans_eq ?_
  rw [integral_add .of_finite .of_finite, integral_const_mul]
  simp

/-- The projection `offPivotProj` is `1`-Lipschitz. -/
private theorem norm_offPivotProj_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (y z : EuclideanSpace ℝ κ) : ‖offPivotProj k₀ y - offPivotProj k₀ z‖ ≤ ‖y - z‖ := by
  rw [← map_sub]
  exact norm_offPivotProj_le k₀ _

/-- The mean square fluctuations of the three overlaps that appear in the field of one spin. -/
private theorem exists_const_localizedGibbs_field_fluctuations_le :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ β : ℝ, 1 < β → ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ (ι : Type u) (κ : Type v) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (k₀ : κ),
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∫ e, ∫ z, (z k₀ - ∫ e, ∫ z, z k₀
              ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]
              ∂signMatrixLaw[ι, κ]) ^ 2
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]
          ∂signMatrixLaw[ι, κ] ≤ K / Fintype.card ι ∧
      ∫ e, ∫ z, (‖offPivotProj k₀ z‖ ^ 2 - ∫ e, ∫ z, ‖offPivotProj k₀ z‖ ^ 2
              ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]
              ∂signMatrixLaw[ι, κ]) ^ 2
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]
          ∂signMatrixLaw[ι, κ] ≤ K / Fintype.card ι ∧
      ∫ e, ∫ p, (⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫ -
              ∫ e, ∫ p, ⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫
              ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e].prod
                hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]
              ∂signMatrixLaw[ι, κ]) ^ 2
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e].prod
              hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]
          ∂signMatrixLaw[ι, κ] ≤ K / Fintype.card ι := by
  obtain ⟨L₀, hL₀, H⟩ := exists_const_localizedGibbs_overlap_fluctuation_le.{u, v, v}
  refine ⟨L₀, hL₀, fun L hL β hβ h m hh hm hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H L hL β hβ h m hh hm hroot
  refine ⟨32 * K, by positivity, fun ι κ _ _ _ _ k₀ hN hM => ?_⟩
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hBR : ∀ z ∈ hopfieldBall[L, β, m; k₀], ‖z‖ ≤ 2 := fun z hz =>
    norm_le_two_of_mem_hopfieldBall (hL₀.trans hL) hβ.le hm.le
      (hroot ▸ (Real.tanh_lt_one _).le) hz
  obtain ⟨F₁, F₂, -⟩ := H ι κ k₀ hN hM
  have hT2 (z) (hz : z ∈ hopfieldBall[L, β, m; k₀]) : ‖offPivotProj k₀ z‖ ≤ 2 :=
    (norm_offPivotProj_le k₀ z).trans (hBR z hz)
  have hTc : Continuous (offPivotProj k₀) := (offPivotProj k₀).continuous_of_finiteDimensional
  have hle (x : ℝ) (hx : x ≤ 32) : K * x / Fintype.card ι ≤ 32 * K / Fintype.card ι := by
    rw [mul_comm 32]
    gcongr
  refine ⟨(F₁ (fun z => z k₀) 1 2 (by fun_prop) zero_le_one
      (fun y _ z _ => by simpa using PiLp.norm_apply_le (y - z) k₀)
      (fun z hz => (PiLp.norm_apply_le z k₀).trans (hBR z hz))).trans (hle _ (by norm_num)),
    (F₁ (fun z => ‖offPivotProj k₀ z‖ ^ 2) 4 4 (by fun_prop) (by norm_num)
      (fun y hy z hz => (abs_norm_sq_linear_sub_le _ (norm_offPivotProj_le k₀) y z).trans
        (mul_le_mul_of_nonneg_right (by linarith [hBR y hy, hBR z hz]) (norm_nonneg _)))
      (fun z hz => ?_)).trans (hle _ (by norm_num)),
    (F₂ (EuclideanSpace ℝ κ) (offPivotProj k₀) 1 2 hTc zero_le_one
      (fun y _ z _ => by rw [one_mul]; exact norm_offPivotProj_sub_le k₀ y z) hT2).trans
      (hle _ (by norm_num))⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hT2 z hz) 2).trans (by norm_num)

/-- The sum of the fourth moments of the coordinates other than `k₀`. -/
private theorem integral_sum_offPivotProj_pow_four_le {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (k₀ : κ) {B : Set (EuclideanSpace ℝ κ)} (hB : IsCompact B)
    (hB0 : volume B ≠ 0) {β h : ℝ} (hN : (1 : ℝ) ≤ Fintype.card ι)
    (hMN : (Fintype.card κ : ℝ) ≤ Fintype.card ι) {K₀ K₃ : ℝ} (hK₃ : 0 ≤ K₃)
    (h4 : ∀ k, ∫ e, ∫ z, (z k - ∫ e, ∫ z, z k ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
        ∂signMatrixLaw[ι, κ]) ^ 4 ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
        ∂signMatrixLaw[ι, κ] ≤ K₃ / Fintype.card ι ^ 2)
    (hk : ∀ k ≠ k₀, |∫ e, ∫ z, z k ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
      ∂signMatrixLaw[ι, κ]| ≤ K₀ / Fintype.card ι) :
    ∫ e, ∫ z, ∑ k, offPivotProj k₀ z k ^ 4 ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
      ∂signMatrixLaw[ι, κ] ≤ (8 * K₃ + 8 * K₀ ^ 4) / Fintype.card ι := by
  have hNr : (0 : ℝ) < Fintype.card ι := one_pos.trans_le hN
  have hprob (e : ι → κ → ℤˣ) : IsProbabilityMeasure hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] :=
    isProbabilityMeasure_localizedGibbs hB hB0
  have hK4 : (0 : ℝ) ≤ K₀ ^ 4 := by positivity
  have hk4 (k : κ) : ∫ e, ∫ z, offPivotProj k₀ z k ^ 4 ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
      ∂signMatrixLaw[ι, κ] ≤
        8 * (K₃ / Fintype.card ι ^ 2) + 8 * (K₀ / Fintype.card ι) ^ 4 := by
    by_cases hkk : k = k₀
    · simp only [offPivotProj_apply, hkk, ite_true, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero]
      positivity
    simp only [offPivotProj_apply, hkk, ite_false]
    exact (integral_integral_pow_four_le (P := signMatrixLaw[ι, κ])
      (fun e => memLp_localizedGibbs hB hB0 (by fun_prop) 4) _).trans (add_le_add
        (mul_le_mul_of_nonneg_left (h4 k) (by norm_num)) (mul_le_mul_of_nonneg_left
          ((Even.pow_abs (by decide) _).symm.trans_le
            (pow_le_pow_left₀ (abs_nonneg _) (hk k hkk) 4)) (by norm_num)))
  have e1 (e : ι → κ → ℤˣ) := integral_finsetSum
    (μ := hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]) Finset.univ
    (f := fun k z => offPivotProj k₀ z k ^ 4) fun k _ =>
      (memLp_localizedGibbs hB hB0 (by fun_prop) 1).integrable le_rfl
  simp only [e1]
  rw [integral_finsetSum _ fun k _ => .of_finite]
  refine (Finset.sum_le_sum fun k _ => hk4 k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e2 : (K₀ / Fintype.card ι) ^ 4 ≤ K₀ ^ 4 / Fintype.card ι ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left hK4 (by positivity) (pow_le_pow_right₀ hN (by norm_num))
  calc _ ≤ (Fintype.card ι : ℝ) * (8 * (K₃ / Fintype.card ι ^ 2) +
        8 * (K₀ ^ 4 / Fintype.card ι ^ 2)) := by gcongr
    _ = _ := by
      field_simp

/-- The four error terms of the cavity estimate, with arbitrary centres `μ` and `r` close to the
means. -/
private theorem integral_fluctuations_localizedGibbs_le {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (k₀ : κ) {B : Set (EuclideanSpace ℝ κ)} (hB : IsCompact B)
    (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ 2) {β h : ℝ} (hN : (1 : ℝ) ≤ Fintype.card ι)
    {K₀ K₂ K₃ μ r ρ : ℝ}
    (b1 : ∫ e, ∫ z, (z k₀ - ∫ e, ∫ z, z k₀ ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
        ∂signMatrixLaw[ι, κ]) ^ 2 ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
        ∂signMatrixLaw[ι, κ] ≤ K₂ / Fintype.card ι)
    (b2 : ∫ e, ∫ z, (‖offPivotProj k₀ z‖ ^ 2 - ρ) ^ 2 ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
        ∂signMatrixLaw[ι, κ] ≤ K₂ / Fintype.card ι)
    (b3 : ∫ e, ∫ p, (⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫ -
          ∫ e, ∫ p, ⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫
            ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e].prod
              hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] ∂signMatrixLaw[ι, κ]) ^ 2
        ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e].prod hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
        ∂signMatrixLaw[ι, κ] ≤ K₂ / Fintype.card ι)
    (b4 : ∫ e, ∫ z, ∑ k, offPivotProj k₀ z k ^ 4 ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
      ∂signMatrixLaw[ι, κ] ≤ K₃ / Fintype.card ι)
    (hμ : |μ - ∫ e, ∫ z, z k₀ ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] ∂signMatrixLaw[ι, κ]| ≤
      K₀ / Fintype.card ι)
    (hr : |r - ∫ e, ‖∫ z, offPivotProj k₀ z ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]‖ ^ 2
      ∂signMatrixLaw[ι, κ]| ≤ K₀ / Fintype.card ι) :
    ∫ e, ∫ p, ((p.1 k₀ - μ) ^ 2 + (‖offPivotProj k₀ p.1‖ ^ 2 - ρ) ^ 2 +
        (⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫ - r) ^ 2 + ∑ k, offPivotProj k₀ p.1 k ^ 4)
      ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e].prod hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
      ∂signMatrixLaw[ι, κ] ≤ (5 * K₂ + 4 * K₀ ^ 2 + K₃) / Fintype.card ι := by
  have hNr : (0 : ℝ) < Fintype.card ι := one_pos.trans_le hN
  have hprob (e : ι → κ → ℤˣ) : IsProbabilityMeasure hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] :=
    isProbabilityMeasure_localizedGibbs hB hB0
  have hTc : Continuous (offPivotProj k₀) := (offPivotProj k₀).continuous_of_finiteDimensional
  have hsq {x y : ℝ} (hx : |x - y| ≤ K₀ / Fintype.card ι) :
      (y - x) ^ 2 ≤ K₀ ^ 2 / Fintype.card ι := by
    rw [← sq_abs, abs_sub_comm]
    refine (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) hNr (le_self_pow₀ hN two_ne_zero)
  have hinner (e : ι → κ → ℤˣ) := integral_prod_inner_eq_norm_integral_sq (𝕜 := ℝ)
    ((memLp_localizedGibbs (β := β) (a := β * Fintype.card ι) (h := h) (s := Finset.univ)
      (x := fun j : ι => pivotRow k₀ (e j)) hB hB0 hTc 1).integrable le_rfl)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hinner
  have t1 := integral_integral_sub_const_sq_le_two_mul (P := signMatrixLaw[ι, κ])
    (G := fun e => hopfieldLocalizedGibbs[ι, β, h, B, k₀; e])
    (F := fun _ z => z k₀) (fun e => memLp_localizedGibbs hB hB0 (by fun_prop) 2)
    (fun _ => .of_finite) (∫ e, ∫ z, z k₀ ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
      ∂signMatrixLaw[ι, κ]) μ
  have t3 := integral_integral_sub_const_sq_le_two_mul (P := signMatrixLaw[ι, κ])
    (G := fun e => hopfieldLocalizedGibbs[ι, β, h, B, k₀; e].prod
      hopfieldLocalizedGibbs[ι, β, h, B, k₀; e])
    (F := fun _ p => ⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫)
    (fun e => (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).2
      (integrable_localizedGibbs_prod hB hB0 _ _ (by fun_prop)))
    (fun _ => .of_finite) (∫ e, ‖∫ z, offPivotProj k₀ z
      ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]‖ ^ 2 ∂signMatrixLaw[ι, κ]) r
  simp only [hinner] at b3
  simp only [integral_prod_fluctuations_eq k₀ ((ae_mem_localizedGibbs hB).mono fun z hz =>
    hBR z hz)]
  rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite,
    integral_add .of_finite .of_finite]
  have h1 := hsq hμ
  have h2 := hsq hr
  have e1 : (5 * K₂ + 4 * K₀ ^ 2 + K₃) / Fintype.card ι = 5 * (K₂ / Fintype.card ι) +
      4 * (K₀ ^ 2 / Fintype.card ι) + K₃ / Fintype.card ι := by ring
  rw [e1]
  linarith only [t1, t3, h1, h2, b1, b2, b3, b4]

/-- **The mean of one spin for the localized Gibbs measure, with error `K / N`.** Let `β > 1`,
`h ≥ 0`, let `m = tanh (β m + h)` be the positive root and `M ≤ m⁴ N / (L β)`. If `μ` and `r` are
the means of `z k₀` and of the overlap off `k₀` up to `K₀ / N`, and if the other coordinates have
means at most `K₀ / N`, then `𝔼 ⟨tanh (β ⟪x i, z⟫ + h)⟩ ^ j` is `𝔼 tanh (β μ + h + β √r g) ^ j` up
to `K / N` for every site `i` and `j = 1, 2`. -/
theorem exists_const_abs_integral_localizedGibbs_tanh_pow_sub_le_div :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ β : ℝ, 1 < β → ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∀ K₀ : ℝ, 0 ≤ K₀ → ∃ K : ℝ, 0 < K ∧
      ∀ (ι : Type u) (κ : Type v) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (k₀ : κ),
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ μ r : ℝ, 0 ≤ r →
      |μ - ∫ e, ∫ z, z k₀ ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]
          ∂signMatrixLaw[ι, κ]| ≤ K₀ / Fintype.card ι →
      |r - ∫ e, ‖∫ z, offPivotProj k₀ z
          ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]‖ ^ 2
          ∂signMatrixLaw[ι, κ]| ≤ K₀ / Fintype.card ι →
      (∀ k ≠ k₀, |∫ e, ∫ z, z k ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]
          ∂signMatrixLaw[ι, κ]| ≤ K₀ / Fintype.card ι) →
      ∀ (i : ι) (j : ℕ), (j = 1 ∨ j = 2) →
      |∫ e, (∫ z, Real.tanh (β * ⟪pivotRow k₀ (e i), z⟫ + h)
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]) ^ j
          ∂signMatrixLaw[ι, κ] -
        ∫ g, Real.tanh (β * μ + h + √(β ^ 2 * r) * g) ^ j ∂gaussianReal 0 1| ≤
          K / Fintype.card ι := by
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_abs_localizedGibbs_erase_mean_sub_le.{u, v}
  obtain ⟨L₂, hL₂, H₂⟩ := exists_const_localizedGibbs_field_fluctuations_le.{u, v}
  obtain ⟨L₃, hL₃, H₃⟩ := exists_const_localizedGibbs_pow_four_sub_mean_le.{u, v}
  refine ⟨max L₁ (max L₂ L₃), le_max_of_le_left hL₁, fun L hL β hβ h m hh hm hroot K₀ hK₀ => ?_⟩
  obtain ⟨hl1, hl⟩ := max_le_iff.1 hL
  obtain ⟨hl2, hl3⟩ := max_le_iff.1 hl
  obtain ⟨K₁, hK₁, H₁⟩ := H₁ L hl1 β hβ h m hh hm hroot
  obtain ⟨K₂, hK₂, H₂⟩ := H₂ L hl2 β hβ h m hh hm hroot
  obtain ⟨K₃, hK₃, H₃⟩ := H₃ L hl3 β hβ h m hh hm hroot
  obtain ⟨K₄, hK₄, H₄⟩ := exists_const_abs_integral_localizedGibbs_tanh_pow_sub_le.{u, v} β h 2
  refine ⟨K₄ * (5 * K₂ + 4 * K₀ ^ 2 + 200 * K₃ + 8 * K₀ ^ 4 + 2 * K₁ + 2 * K₀), by positivity, ?_⟩
  intro ι κ _ _ _ _ k₀ hN hM μ r hr hμ hrr hk i j hj
  have hL1 : 1 ≤ L := hL₁.trans hl1
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 hN
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  have hMN : (Fintype.card κ : ℝ) ≤ Fintype.card ι := hM.trans (mul_le_of_le_one_left
    (Nat.cast_nonneg _) (div_le_one_of_le₀ ((pow_le_one₀ hm.le hm1).trans
      (one_le_mul_of_one_le_of_one_le hL1 hβ.le)) (by positivity)))
  have hB : IsCompact hopfieldBall[L, β, m; k₀] := isCompact_closedBall _ _
  have hB0 : volume hopfieldBall[L, β, m; k₀] ≠ 0 :=
    (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
  have hBR : ∀ z ∈ hopfieldBall[L, β, m; k₀], ‖z‖ ≤ 2 := fun z hz =>
    norm_le_two_of_mem_hopfieldBall hL1 hβ.le hm.le hm1 hz
  have H₁ := H₁ ι κ k₀ hN hM i
  obtain ⟨b1, b2, b3⟩ := H₂ ι κ k₀ hN hM
  have hTc : Continuous (offPivotProj k₀) := (offPivotProj k₀).continuous_of_finiteDimensional
  have t4 := integral_sum_offPivotProj_pow_four_le k₀ hB hB0 hN1 hMN (K₃ := 25 * K₃)
    (by positivity) (fun k => (H₃ ι κ k₀ hN hM (fun z => z k) 1 2 (by fun_prop) zero_le_one
      (fun y _ z _ => by simpa using PiLp.norm_apply_le (y - z) k)
      (fun z hz => (PiLp.norm_apply_le z k).trans (hBR z hz))).trans_eq (by ring)) hk
  have key := (H₄ k₀ hB hB0 hBR (β * Fintype.card ι) μ (∫ e, ∫ z, ‖offPivotProj k₀ z‖ ^ 2
    ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e] ∂signMatrixLaw[ι, κ])
    hr i j hj).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (integral_fluctuations_localizedGibbs_le k₀ hB hB0 hBR hN1 b1 b2 b3 t4 hμ hrr)
      ((abs_sub_le _ _ _).trans (add_le_add H₁.1 ((abs_sub_comm _ _).trans_le hμ))))
      ((abs_sub_le _ _ _).trans (add_le_add H₁.2 ((abs_sub_comm _ _).trans_le hrr)))) hK₄.le)
  exact key.trans_eq (by ring)

end SpinGlasses
