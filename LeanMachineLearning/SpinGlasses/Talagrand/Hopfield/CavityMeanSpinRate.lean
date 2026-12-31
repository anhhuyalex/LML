/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityMeanSpin
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurvatureConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedOverlapRate
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.QuadraticFormBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GramKernel
import LeanMachineLearning.ForMathlib.Probability.Moments.ConditionalTransfer
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedDisorderVariance
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapFourthMoments

/-!
# The mean of one spin for the localized Gibbs measure, with error `K / N`

Let the load satisfy `M ≤ m⁴ N / (L β)`. The mean square fluctuations of the overlaps are at most
`K / N` and the fourth moments of the magnetizations are at most `K / N²`. So the general estimate
of `CavityMeanSpin.lean` has an error of order `K / N`. The means of the overlaps without one row
are replaced by the means with all rows, which costs `K / N` as well. All estimates hold for the
images of the rows under a linear contraction `A` that fixes `e_{k₀}`, uniformly in `A`.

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

/-- Two means over a finite probability space are within `D / N` if the mean square of the
difference is at most `(32 / (κ N))² c + 16 p` with `p ≤ K / N²`. This is the form of the bounds for
the removal of one row, where `p` is the probability that the exponent is not concave. -/
private theorem abs_integral_sub_integral_le_div {X : Type*} [MeasurableSpace X] [Finite X]
    [MeasurableSingletonClass X] {P : Measure X} [IsProbabilityMeasure P] {f g : X → ℝ}
    {N κ c p K D : ℝ} (hN : 0 < N) (hc : 0 ≤ c) (hK : 0 ≤ K) (hp : p ≤ K / N ^ 2)
    (h : ∫ x, (g x - f x) ^ 2 ∂P ≤ (32 / (κ * N)) ^ 2 * c + 16 * p)
    (hD : (32 / κ) ^ 2 * c + 16 * K + 1 ≤ D) : |∫ x, f x ∂P - ∫ x, g x ∂P| ≤ D / N := by
  have h0 : 0 ≤ (32 / κ) ^ 2 * c + 16 * K := by positivity
  have h1 : (32 / (κ * N)) ^ 2 * c + 16 * p ≤ ((32 / κ) ^ 2 * c + 16 * K) / N ^ 2 := by
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hp (by norm_num)) _).trans_eq ?_
    rw [← div_div, div_pow _ N]
    ring
  rw [abs_sub_comm, ← integral_sub .of_finite .of_finite]
  refine abs_le_of_sq_le_sq (((pow_integral_le_integral_pow_of_even even_two .of_finite).trans
    (h.trans h1)).trans ?_) (div_nonneg (by linarith) hN.le)
  rw [div_pow D]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (by linarith : _ ≤ D).trans (le_self_pow₀ (by linarith) two_ne_zero)

section Contraction

variable {κ : Type*} [Fintype κ] {T : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}

/-- The coordinates of the image of `z` under a contraction are at most `‖z‖`. -/
private theorem abs_apply_le (hT : ∀ z, ‖T z‖ ≤ ‖z‖) (k : κ) (z : EuclideanSpace ℝ κ) :
    |T z k| ≤ ‖z‖ :=
  (PiLp.norm_apply_le _ k).trans (hT z)

/-- The coordinates of the image under a linear contraction are `1`-Lipschitz. -/
private theorem abs_apply_sub_le (hT : ∀ z, ‖T z‖ ≤ ‖z‖) (k : κ) (y z : EuclideanSpace ℝ κ) :
    |T y k - T z k| ≤ ‖y - z‖ := by
  rw [← PiLp.sub_apply, ← map_sub]
  exact abs_apply_le hT k _

variable [DecidableEq κ] (k₀ : κ)

/-- The part of the image off `k₀` is a contraction of `z`. -/
private theorem norm_offPivotProj_apply_le (hT : ∀ z, ‖T z‖ ≤ ‖z‖) (z : EuclideanSpace ℝ κ) :
    ‖offPivotProj k₀ (T z)‖ ≤ ‖z‖ :=
  (norm_offPivotProj_le k₀ _).trans (hT z)

/-- The part of the image off `k₀` is `1`-Lipschitz in `z`. -/
private theorem norm_offPivotProj_apply_sub_le (hT : ∀ z, ‖T z‖ ≤ ‖z‖)
    (y z : EuclideanSpace ℝ κ) :
    ‖offPivotProj k₀ (T y) - offPivotProj k₀ (T z)‖ ≤ ‖y - z‖ := by
  rw [← map_sub, ← map_sub]
  exact norm_offPivotProj_apply_le k₀ hT _

end Contraction

/-- **The removal of one row changes the means by `K / N`.** Let `β > 1`, `h ≥ 0`, let
`m = tanh (β m + h)` be the positive root and `M ≤ m⁴ N / (L β)`. For the localized Gibbs measure on
the ball of the localization theorem and the rows `A (pivotRow k₀ (e j))`, where `A` is a linear
contraction that fixes `e_{k₀}`, let `y = A† z`. Then `𝔼 ⟨y k₀⟩` and `𝔼 ‖⟨T y⟩‖²`, where `T` removes
the coordinate `k₀`, change by at most `K / N` if the row of one site is removed. The constant does
not depend on `A`. -/
theorem exists_const_abs_localizedGibbs_erase_mean_sub_le :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ β : ℝ, 1 < β → ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ (ι : Type u) (κ : Type v) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (k₀ : κ),
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}, ‖A‖ ≤ 1 →
      A (EuclideanSpace.single k₀ 1) = EuclideanSpace.single k₀ 1 →
      ∀ i : ι,
      |∫ e, ∫ z, A.adjoint z k₀ ∂localizedGibbs hopfieldBall[L, β, m; k₀] β (β * Fintype.card ι) h
            (Finset.univ.erase i) (fun l => A (pivotRow k₀ (e l))) ∂signMatrixLaw[ι, κ] -
          ∫ e, ∫ z, A.adjoint z k₀
              ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e]
            ∂signMatrixLaw[ι, κ]| ≤ K / Fintype.card ι ∧
      |∫ e, ‖∫ z, offPivotProj k₀ (A.adjoint z) ∂localizedGibbs hopfieldBall[L, β, m; k₀] β
            (β * Fintype.card ι) h (Finset.univ.erase i) (fun l => A (pivotRow k₀ (e l)))‖ ^ 2
            ∂signMatrixLaw[ι, κ] -
          ∫ e, ‖∫ z, offPivotProj k₀ (A.adjoint z)
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e]‖ ^ 2
            ∂signMatrixLaw[ι, κ]| ≤ K / Fintype.card ι := by
  obtain ⟨L₀, hL₀, H⟩ := exists_const_measureReal_pivotRow_not_concaveOn_or_gt_le.{u, v}
  refine ⟨L₀, hL₀, fun L hL β hβ h m hh hm hroot => ?_⟩
  obtain ⟨κ', hκ', H⟩ := H L hL β hβ
  obtain ⟨K, hK, H⟩ := H h m hh hm hroot
  have hC := rowMomentBound_pos β h 2
  set C := rowMomentBound β h 2
  refine ⟨(32 / κ') ^ 2 * 34 * C + 16 * K + 1, by positivity,
    fun ι κ _ _ _ _ k₀ hN hM A hA hAk i => ?_⟩
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 hN
  have hNr : (0 : ℝ) < Fintype.card ι := one_pos.trans_le hN1
  have hr := integral_exp_inner_map_pivotRow_le k₀ hA
  have hT := ContinuousLinearMap.norm_adjoint_apply_le_of_opNorm_le_one hA
  have hB : IsCompact hopfieldBall[L, β, m; k₀] := isCompact_closedBall _ _
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hB0 : volume hopfieldBall[L, β, m; k₀] ≠ 0 :=
    (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
  have hBR : ∀ z ∈ hopfieldBall[L, β, m; k₀], ‖z‖ ≤ 2 := fun z hz =>
    norm_le_two_of_mem_hopfieldBall hL1 hβ.le hm.le (hroot ▸ (Real.tanh_lt_one _).le) hz
  have hκN : 0 < κ' * Fintype.card ι := by positivity
  have hp1 : signMatrixLaw[ι, κ].real {e | ¬ ConcaveOn ℝ hopfieldBall[L, β, m; k₀] fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪A (pivotRow k₀ (e j)), z⟫ + h)) -
        β * Fintype.card ι / 2 * ‖z‖ ^ 2 + κ' * Fintype.card ι * ‖z‖ ^ 2} ≤
      K / Fintype.card ι ^ 2 := by
    refine ((measureReal_mono ?_).trans (H ι κ k₀ hN hM hA hAk)).trans
      ?_
    · exact fun e he hc => he hc.1
    exact div_le_div_of_nonneg_left hK.le (by positivity) (pow_le_pow_right₀ hN1 (by norm_num))
  generalize A.adjoint = T at hT ⊢
  constructor
  · refine abs_integral_sub_integral_le_div (κ := κ') (c := C) hNr hC.le hK.le hp1
      ((integral_sq_localizedGibbs_univ_sub_erase_le (a := β * Fintype.card ι) (β := β)
      (h := h) hr hB hB0 hBR hκN (F := fun z => T z k₀) (A := 1) (D := 2)
      (by fun_prop) zero_le_one
      (fun y _ z _ => (abs_apply_sub_le hT k₀ y z).trans_eq (one_mul _).symm)
      (fun z hz => (abs_apply_le hT k₀ z).trans (hBR z hz)) i).trans_eq (by ring))
      (by linarith [mul_nonneg (sq_nonneg (32 / κ')) hC.le])
  · exact abs_integral_sub_integral_le_div (κ := κ') (c := 34 * C) hNr (by positivity) hK.le hp1
      ((integral_sq_norm_sq_localizedGibbs_univ_sub_erase_le (a := β * Fintype.card ι) (β := β)
      (h := h) hr hB hB0 hBR hκN (T := fun z => offPivotProj k₀ (T z)) (A := 1) (D := 2)
      ((offPivotProj k₀).continuous_of_finiteDimensional.comp T.continuous) zero_le_one
      (fun y _ z _ => (norm_offPivotProj_apply_sub_le k₀ hT y z).trans_eq (one_mul _).symm)
      (fun z hz => (norm_offPivotProj_apply_le k₀ hT z).trans (hBR z hz)) i).trans_eq (by ring))
      (by linarith)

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

section RandomMeasure

/-! ### The error terms for a random measure on a ball

The three estimates hold for random probability measures `G x` on a set `B` in the ball of radius
`2` and for a linear contraction `T`. In the application the measures are the localized Gibbs
measures and `T` is the adjoint of the map `A` of the rows. -/

variable {X κ : Type*} [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X] {P : Measure X}
  [IsProbabilityMeasure P] [Fintype κ] [DecidableEq κ] (k₀ : κ)
  {T : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ} {G : X → Measure (EuclideanSpace ℝ κ)}
  {B : Set (EuclideanSpace ℝ κ)} {N : ℝ}

omit [Finite X] [MeasurableSingletonClass X] [IsProbabilityMeasure P] in
/-- The mean square fluctuations of the three overlaps that appear in the field of one spin, from
the bounds for Lipschitz functions and for the overlaps of Lipschitz maps. -/
private theorem field_fluctuations_le (hT : ∀ z, ‖T z‖ ≤ ‖z‖) (hB2 : ∀ z ∈ B, ‖z‖ ≤ 2)
    (hN : 0 < N) {K : ℝ} (hK : 0 ≤ K)
    (F₁ : ∀ (F : EuclideanSpace ℝ κ → ℝ) (a D : ℝ), Continuous F → 0 ≤ a →
      (∀ y ∈ B, ∀ z ∈ B, |F y - F z| ≤ a * ‖y - z‖) → (∀ z ∈ B, |F z| ≤ D) →
      ∫ x, ∫ z, (F z - ∫ x, ∫ z, F z ∂G x ∂P) ^ 2 ∂G x ∂P ≤ K * (a ^ 2 + D ^ 2) / N)
    (F₂ : ∀ (U : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (a D : ℝ), Continuous U → 0 ≤ a →
      (∀ y ∈ B, ∀ z ∈ B, ‖U y - U z‖ ≤ a * ‖y - z‖) → (∀ z ∈ B, ‖U z‖ ≤ D) →
      ∫ x, ∫ p, (⟪U p.1, U p.2⟫ - ∫ x, ∫ p, ⟪U p.1, U p.2⟫ ∂(G x).prod (G x) ∂P) ^ 2
        ∂(G x).prod (G x) ∂P ≤ K * (a ^ 2 + D ^ 2) ^ 2 / N) :
    ∫ x, ∫ z, (T z k₀ - ∫ x, ∫ z, T z k₀ ∂G x ∂P) ^ 2 ∂G x ∂P ≤ 32 * K / N ∧
      ∫ x, ∫ z, (‖offPivotProj k₀ (T z)‖ ^ 2 -
        ∫ x, ∫ z, ‖offPivotProj k₀ (T z)‖ ^ 2 ∂G x ∂P) ^ 2 ∂G x ∂P ≤ 32 * K / N ∧
      ∫ x, ∫ p, (⟪offPivotProj k₀ (T p.1), offPivotProj k₀ (T p.2)⟫ -
        ∫ x, ∫ p, ⟪offPivotProj k₀ (T p.1), offPivotProj k₀ (T p.2)⟫
          ∂(G x).prod (G x) ∂P) ^ 2 ∂(G x).prod (G x) ∂P ≤ 32 * K / N := by
  have hT2 (z) (hz : z ∈ B) : ‖offPivotProj k₀ (T z)‖ ≤ 2 :=
    (norm_offPivotProj_apply_le k₀ hT z).trans (hB2 z hz)
  have hTc : Continuous fun z => offPivotProj k₀ (T z) :=
    (offPivotProj k₀).continuous_of_finiteDimensional.comp T.continuous
  have hle (x : ℝ) (hx : x ≤ 32) : K * x / N ≤ 32 * K / N := by
    rw [mul_comm 32]
    gcongr
  refine ⟨(F₁ (fun z => T z k₀) 1 2 (by fun_prop) zero_le_one
      (fun y _ z _ => (abs_apply_sub_le hT k₀ y z).trans_eq (one_mul _).symm)
      (fun z hz => (abs_apply_le hT k₀ z).trans (hB2 z hz))).trans (hle _ (by norm_num)),
    (F₁ (fun z => ‖offPivotProj k₀ (T z)‖ ^ 2) 4 4 (hTc.norm.pow 2) (by norm_num)
      (fun y hy z hz => (abs_norm_sq_linear_sub_le
        ((offPivotProj k₀).comp T.toLinearMap)
        (norm_offPivotProj_apply_le k₀ hT) y z).trans
        (mul_le_mul_of_nonneg_right (by linarith [hB2 y hy, hB2 z hz]) (norm_nonneg _)))
      (fun z hz => ?_)).trans (hle _ (by norm_num)),
    (F₂ (fun z => offPivotProj k₀ (T z)) 1 2 hTc zero_le_one
      (fun y _ z _ => (norm_offPivotProj_apply_sub_le k₀ hT y z).trans_eq (one_mul _).symm)
      hT2).trans (hle _ (by norm_num))⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hT2 z hz) 2).trans (by norm_num)

variable [∀ x, IsProbabilityMeasure (G x)]

/-- The sum of the fourth moments of the coordinates other than `k₀`. -/
private theorem integral_sum_offPivotProj_pow_four_le (hT : ∀ z, ‖T z‖ ≤ ‖z‖)
    (hG : ∀ x, ∀ᵐ z ∂G x, ‖z‖ ≤ 2) (hN : 1 ≤ N) (hMN : (Fintype.card κ : ℝ) ≤ N)
    {K₀ K₃ : ℝ} (hK₃ : 0 ≤ K₃)
    (h4 : ∀ k, ∫ x, ∫ z, (T z k - ∫ x, ∫ z, T z k ∂G x ∂P) ^ 4 ∂G x ∂P ≤
      K₃ / N ^ 2)
    (hk : ∀ k ≠ k₀, |∫ x, ∫ z, T z k ∂G x ∂P| ≤ K₀ / N) :
    ∫ x, ∫ z, ∑ k, offPivotProj k₀ (T z) k ^ 4 ∂G x ∂P ≤
      (8 * K₃ + 8 * K₀ ^ 4) / N := by
  have hNr : 0 < N := one_pos.trans_le hN
  have hK4 : (0 : ℝ) ≤ K₀ ^ 4 := by positivity
  have hmem (k : κ) (x : X) : MemLp (fun z => T z k) 4 (G x) :=
    .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 2
      ((hG x).mono fun z hz => (abs_apply_le hT k z).trans hz)
  have hi (k : κ) (x : X) : Integrable (fun z => offPivotProj k₀ (T z) k ^ 4) (G x) := by
    by_cases hkk : k = k₀
    · simp [offPivotProj_apply, hkk]
    simp only [offPivotProj_apply, hkk, ite_false]
    exact integrable_comp_of_ae_mem_isCompact (X := id) (isCompact_closedBall 0 2)
      aestronglyMeasurable_id ((hG x).mono fun z hz => mem_closedBall_zero_iff.2 hz)
      (f := fun z => T z k ^ 4) (by fun_prop)
  have hk4 (k : κ) : ∫ x, ∫ z, offPivotProj k₀ (T z) k ^ 4 ∂G x ∂P ≤
      8 * (K₃ / N ^ 2) + 8 * (K₀ / N) ^ 4 := by
    by_cases hkk : k = k₀
    · simp only [offPivotProj_apply, hkk, ite_true, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero]
      positivity
    simp only [offPivotProj_apply, hkk, ite_false]
    exact (integral_integral_pow_four_le (hmem k) _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (h4 k) (by norm_num)) (mul_le_mul_of_nonneg_left
        ((Even.pow_abs (by decide) _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (hk k hkk) 4)) (by norm_num)))
  simp only [fun x => integral_finsetSum (μ := G x) Finset.univ fun k _ => hi k x]
  rw [integral_finsetSum _ fun k _ => .of_finite]
  refine (Finset.sum_le_sum fun k _ => hk4 k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e2 : (K₀ / N) ^ 4 ≤ K₀ ^ 4 / N ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left hK4 (by positivity) (pow_le_pow_right₀ hN (by norm_num))
  calc _ ≤ N * (8 * (K₃ / N ^ 2) + 8 * (K₀ ^ 4 / N ^ 2)) := by gcongr
    _ = _ := by field_simp

/-- The four error terms of the cavity estimate, with arbitrary centres `μ` and `r` close to the
means. -/
private theorem integral_fluctuations_le {R : ℝ} (hG : ∀ x, ∀ᵐ z ∂G x, ‖z‖ ≤ R) (hN : 1 ≤ N)
    {K₀ K₂ K₃ μ r ρ : ℝ}
    (b1 : ∫ x, ∫ z, (T z k₀ - ∫ x, ∫ z, T z k₀ ∂G x ∂P) ^ 2 ∂G x ∂P ≤ K₂ / N)
    (b2 : ∫ x, ∫ z, (‖offPivotProj k₀ (T z)‖ ^ 2 - ρ) ^ 2 ∂G x ∂P ≤ K₂ / N)
    (b3 : ∫ x, ∫ p, (⟪offPivotProj k₀ (T p.1), offPivotProj k₀ (T p.2)⟫ -
        ∫ x, ∫ p, ⟪offPivotProj k₀ (T p.1), offPivotProj k₀ (T p.2)⟫ ∂(G x).prod (G x) ∂P) ^ 2
      ∂(G x).prod (G x) ∂P ≤ K₂ / N)
    (b4 : ∫ x, ∫ z, ∑ k, offPivotProj k₀ (T z) k ^ 4 ∂G x ∂P ≤ K₃ / N)
    (hμ : |μ - ∫ x, ∫ z, T z k₀ ∂G x ∂P| ≤ K₀ / N)
    (hr : |r - ∫ x, ‖∫ z, offPivotProj k₀ (T z) ∂G x‖ ^ 2 ∂P| ≤ K₀ / N) :
    ∫ x, ∫ p, ((T p.1 k₀ - μ) ^ 2 + (‖offPivotProj k₀ (T p.1)‖ ^ 2 - ρ) ^ 2 +
        (⟪offPivotProj k₀ (T p.1), offPivotProj k₀ (T p.2)⟫ - r) ^ 2 +
        ∑ k, offPivotProj k₀ (T p.1) k ^ 4) ∂(G x).prod (G x) ∂P ≤
      (5 * K₂ + 4 * K₀ ^ 2 + K₃) / N := by
  have hNr : 0 < N := one_pos.trans_le hN
  have hTc : Continuous fun z => offPivotProj k₀ (T z) :=
    (offPivotProj k₀).continuous_of_finiteDimensional.comp T.continuous
  have hsq {x y : ℝ} (hx : |x - y| ≤ K₀ / N) : (y - x) ^ 2 ≤ K₀ ^ 2 / N := by
    rw [← sq_abs, abs_sub_comm]
    refine (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) hNr (le_self_pow₀ hN two_ne_zero)
  have hball (x : X) : ∀ᵐ z ∂G x, id z ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R :=
    (hG x).mono fun z hz => mem_closedBall_zero_iff.2 hz
  have hinner (x : X) := integral_prod_inner_eq_norm_integral_sq (𝕜 := ℝ)
    (integrable_comp_of_ae_mem_isCompact (isCompact_closedBall 0 R) aestronglyMeasurable_id
      (hball x) hTc)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hinner
  have t1 := integral_integral_sub_const_sq_le_two_mul (P := P) (G := G)
    (F := fun _ z => T z k₀) (fun x => (memLp_two_iff_integrable_sq
      (Continuous.aestronglyMeasurable (by fun_prop))).2 (integrable_comp_of_ae_mem_isCompact
        (isCompact_closedBall 0 R) aestronglyMeasurable_id (hball x) (f := fun z => T z k₀ ^ 2)
        (by fun_prop)))
    (fun _ => .of_finite) (∫ x, ∫ z, T z k₀ ∂G x ∂P) μ
  have t3 := integral_integral_sub_const_sq_le_two_mul (P := P) (G := fun x => (G x).prod (G x))
    (F := fun _ p => ⟪offPivotProj k₀ (T p.1), offPivotProj k₀ (T p.2)⟫)
    (fun x => (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).2
      (integrable_prod_of_ae_norm_le (hG x) (by fun_prop)))
    (fun _ => .of_finite) (∫ x, ‖∫ z, offPivotProj k₀ (T z) ∂G x‖ ^ 2 ∂P) r
  simp only [hinner] at b3
  simp only [fun x => integral_prod_fluctuations_eq k₀ (hG x) T.continuous]
  rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite,
    integral_add .of_finite .of_finite]
  have e1 : (5 * K₂ + 4 * K₀ ^ 2 + K₃) / N = 5 * (K₂ / N) + 4 * (K₀ ^ 2 / N) + K₃ / N := by ring
  rw [e1]
  linarith only [t1, t3, hsq hμ, hsq hr, b1, b2, b3, b4]

end RandomMeasure

/-- **The mean of one spin for the localized Gibbs measure, with error `K / N`.** Let `β > 1`,
`h ≥ 0`, let `m = tanh (β m + h)` be the positive root and `M ≤ m⁴ N / (L β)`. Let the rows be
`x j = A (pivotRow k₀ (e j))` for a linear contraction `A` that fixes `e_{k₀}`, and let `y = A† z`.
If `μ` and `r` are the means of `y k₀` and of the overlap of `y` off `k₀` up to `K₀ / N`, and if the
other coordinates of `y` have means at most `K₀ / N`, then `𝔼 ⟨tanh (β ⟪x i, z⟫ + h)⟩ ^ j` is
`𝔼 tanh (β μ + h + β √r g) ^ j` up to `K / N` for every site `i` and `j = 1, 2`. The constant does
not depend on `A`. -/
theorem exists_const_abs_integral_localizedGibbs_tanh_pow_sub_le_div :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ β : ℝ, 1 < β → ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∀ K₀ : ℝ, 0 ≤ K₀ → ∃ K : ℝ, 0 < K ∧
      ∀ (ι : Type u) (κ : Type v) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (k₀ : κ),
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}, ‖A‖ ≤ 1 →
      A (EuclideanSpace.single k₀ 1) = EuclideanSpace.single k₀ 1 →
      ∀ μ r : ℝ, 0 ≤ r →
      |μ - ∫ e, ∫ z, A.adjoint z k₀
          ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e]
          ∂signMatrixLaw[ι, κ]| ≤ K₀ / Fintype.card ι →
      |r - ∫ e, ‖∫ z, offPivotProj k₀ (A.adjoint z)
          ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e]‖ ^ 2
          ∂signMatrixLaw[ι, κ]| ≤ K₀ / Fintype.card ι →
      (∀ k ≠ k₀, |∫ e, ∫ z, A.adjoint z k
        ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e]
          ∂signMatrixLaw[ι, κ]| ≤ K₀ / Fintype.card ι) →
      ∀ (i : ι) (j : ℕ), (j = 1 ∨ j = 2) →
      |∫ e, (∫ z, Real.tanh (β * ⟪A (pivotRow k₀ (e i)), z⟫ + h)
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e]) ^ j
          ∂signMatrixLaw[ι, κ] -
        ∫ g, Real.tanh (β * μ + h + √(β ^ 2 * r) * g) ^ j ∂gaussianReal 0 1| ≤
          K / Fintype.card ι := by
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_abs_localizedGibbs_erase_mean_sub_le.{u, v}
  obtain ⟨L₂, hL₂, H₂⟩ := exists_const_localizedGibbs_overlap_fluctuation_le.{u, v, v}
  obtain ⟨L₃, hL₃, H₃⟩ := exists_const_localizedGibbs_pow_four_sub_mean_le.{u, v}
  refine ⟨max L₁ (max L₂ L₃), le_max_of_le_left hL₁, fun L hL β hβ h m hh hm hroot K₀ hK₀ => ?_⟩
  obtain ⟨hl1, hl⟩ := max_le_iff.1 hL
  obtain ⟨hl2, hl3⟩ := max_le_iff.1 hl
  obtain ⟨K₁, hK₁, H₁⟩ := H₁ L hl1 β hβ h m hh hm hroot
  obtain ⟨K₂, hK₂, H₂⟩ := H₂ L hl2 β hβ h m hh hm hroot
  obtain ⟨K₃, hK₃, H₃⟩ := H₃ L hl3 β hβ h m hh hm hroot
  obtain ⟨K₄, hK₄, H₄⟩ := exists_const_abs_integral_localizedGibbs_tanh_pow_sub_le.{u, v} β h 2
  refine ⟨K₄ * (5 * (32 * K₂) + 4 * K₀ ^ 2 + 200 * K₃ + 8 * K₀ ^ 4 + 2 * K₁ + 2 * K₀),
    by positivity, ?_⟩
  intro ι κ _ _ _ _ k₀ hN hM A hA hAk μ r hr hμ hrr hk i j hj
  have hL1 : 1 ≤ L := hL₁.trans hl1
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 hN
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  have hMN : (Fintype.card κ : ℝ) ≤ Fintype.card ι :=
    le_of_hopfield_load hL1 hβ.le hm.le hm1 (Nat.cast_nonneg _) hM
  have hB : IsCompact hopfieldBall[L, β, m; k₀] := isCompact_closedBall _ _
  have hB0 : volume hopfieldBall[L, β, m; k₀] ≠ 0 :=
    (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
  have hBR : ∀ z ∈ hopfieldBall[L, β, m; k₀], ‖z‖ ≤ 2 := fun z hz =>
    norm_le_two_of_mem_hopfieldBall hL1 hβ.le hm.le hm1 hz
  have H₁ := H₁ ι κ k₀ hN hM hA hAk i
  have hT := ContinuousLinearMap.norm_adjoint_apply_le_of_opNorm_le_one hA
  obtain ⟨F₁, F₂, -⟩ := H₂ ι κ k₀ hN hM hA hAk
  have hprob (e : ι → κ → ℤˣ) : IsProbabilityMeasure
      hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e] :=
    isProbabilityMeasure_localizedGibbs hB hB0
  have hG (e : ι → κ → ℤˣ) : ∀ᵐ z
      ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e], ‖z‖ ≤ 2 :=
    (ae_mem_localizedGibbs hB).mono hBR
  obtain ⟨b1, b2, b3⟩ := field_fluctuations_le k₀ hT hBR (one_pos.trans_le hN1) hK₂.le F₁
    (F₂ (EuclideanSpace ℝ κ))
  have t4 := integral_sum_offPivotProj_pow_four_le k₀ hT hG hN1 hMN (K₃ := 25 * K₃)
    (by positivity) (fun k => (H₃ ι κ k₀ hN hM hA hAk
      (fun z => A.adjoint z k) 1 2 (by fun_prop) zero_le_one
      (fun y _ z _ => (abs_apply_sub_le hT k y z).trans_eq (one_mul _).symm)
      (fun z hz => (abs_apply_le hT k z).trans (hBR z hz))).trans_eq (by ring)) hk
  have key := (H₄ k₀ hA hB hB0 hBR (β * Fintype.card ι) μ
    (∫ e, ∫ z, ‖offPivotProj k₀ (A.adjoint z)‖ ^ 2
      ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e] ∂signMatrixLaw[ι, κ])
    hr i j hj).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (integral_fluctuations_le k₀ hG hN1 b1 b2 b3 t4 hμ hrr)
      ((abs_sub_le _ _ _).trans (add_le_add H₁.1 ((abs_sub_comm _ _).trans_le hμ))))
      ((abs_sub_le _ _ _).trans (add_le_add H₁.2 ((abs_sub_comm _ _).trans_le hrr)))) hK₄.le)
  exact key.trans_eq (by ring)

end SpinGlasses
