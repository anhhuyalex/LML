/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import Mathlib.Analysis.PSeries

/-!
# The maximum of independent standard Gaussian variables is at least `c √(log N)`

For `c < √2`, the probability that `N` independent standard Gaussian variables are all below
`c √(log N)` is at most `exp (-N ^ b)` for some `b > 0` and large `N`. By the Borel–Cantelli lemma,
for a sequence of vectors whose sizes grow like a power of the index, the maximum is almost surely
at least `c √(log N)` from some index on, whatever the dependence between the vectors.

## Main results

* `ProbabilityTheory.eventually_rpow_neg_le_measureReal_gaussianReal_Ici`: a Gaussian variable
  exceeds `c √(log N)` with probability at least `N ^ (-a)`, if `c² / 2 < a`.
* `ProbabilityTheory.exists_measureReal_pi_gaussianReal_forall_lt_le`: the bound `exp (-N ^ b)`.
* `ProbabilityTheory.ae_eventually_exists_le_of_hasLaw_pi_gaussianReal`: the almost sure bound.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 5.1 and
  Example 5.37.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- If `c² / 2 < a`, a standard Gaussian variable is at least `c √(log N)` with probability at least
`N ^ (-a)`, for large `N`. -/
theorem eventually_rpow_neg_le_measureReal_gaussianReal_Ici {a c : ℝ} (hc : 0 < c)
    (hac : c ^ 2 / 2 < a) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-a) ≤ (gaussianReal 0 1).real (Ici (c * √(Real.log N))) := by
  have hb : 0 < a - c ^ 2 / 2 := sub_pos.2 hac
  have hlog : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := ((isLittleO_log_rpow_atTop hb).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (c := (√(2 * Real.pi) * (2 * c))⁻¹) (by positivity)
  filter_upwards [hsmall, hlog.eventually_ge_atTop (max 1 (1 / c ^ 2)), eventually_gt_atTop 0]
    with N hN hlogN hN0
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  set l := Real.log N with hl
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hlogN
  have hv : 1 ≤ c * √l := by
    have h1 : 1 ≤ c ^ 2 * l := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < c ^ 2)).1 ((le_max_right _ _).trans hlogN)
      linarith
    rw [← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg c)]
    exact Real.one_le_sqrt.2 h1
  refine le_trans ?_ (gaussianPDFReal_div_le_measureReal_Ici hv)
  have hpdf : gaussianPDFReal 0 1 (c * √l) = (√(2 * Real.pi))⁻¹ * (N : ℝ) ^ (-(c ^ 2 / 2)) := by
    rw [gaussianPDFReal, Real.rpow_def_of_pos hN0', ← hl]
    have : (c * √l) ^ 2 = c ^ 2 * l := by rw [mul_pow, Real.sq_sqrt (by linarith)]
    simp only [NNReal.coe_one, mul_one, sub_zero, this]
    congr 2
    ring
  have hbound : √(2 * Real.pi) * (2 * c) * √l ≤ (N : ℝ) ^ (a - c ^ 2 / 2) := by
    have h1 : √l ≤ l := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    simp only [Function.comp_apply, ← hl, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hl1),
      abs_of_pos (Real.rpow_pos_of_pos hN0' _)] at hN
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at hN
    calc _ ≤ √(2 * Real.pi) * (2 * c) * l := by gcongr
      _ ≤ _ := by linarith
  rw [hpdf, le_div_iff₀ (by positivity)]
  calc (N : ℝ) ^ (-a) * (2 * (c * √l))
      = (√(2 * Real.pi))⁻¹ * ((N : ℝ) ^ (-a) * (√(2 * Real.pi) * (2 * c) * √l)) := by
        field_simp
    _ ≤ (√(2 * Real.pi))⁻¹ * ((N : ℝ) ^ (-a) * (N : ℝ) ^ (a - c ^ 2 / 2)) := by gcongr
    _ = _ := by
        rw [← Real.rpow_add hN0']
        congr 2
        ring

/-- **The maximum of independent Gaussian variables**: if `c < √2`, there is `b > 0` such that for
large `N` the probability that `N` independent standard Gaussian variables are all below
`c √(log N)` is at most `exp (-N ^ b)`. -/
theorem exists_measureReal_pi_gaussianReal_forall_lt_le {c : ℝ} (hc : c < √2) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, ∀ (κ : Type*) [Fintype κ], Fintype.card κ = N →
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1).real {z | ∀ i, z i < c * √(Real.log N)} ≤
        Real.exp (-(N : ℝ) ^ b) := by
  obtain ⟨c', hc', hc2⟩ := exists_between (max_lt hc (Real.sqrt_pos.2 two_pos))
  have hc0 : 0 < c' := (le_max_right _ _).trans_lt hc'
  have hcc' : c ≤ c' := (le_max_left _ _).trans hc'.le
  have hc2' : c' ^ 2 / 2 < 1 := by linarith [(Real.lt_sqrt hc0.le).1 hc2]
  obtain ⟨a, hca, ha1⟩ := exists_between hc2'
  refine ⟨1 - a, sub_pos.2 ha1, ?_⟩
  filter_upwards [eventually_rpow_neg_le_measureReal_gaussianReal_Ici hc0 hca,
    eventually_gt_atTop 0] with N hN hN0 κ _ hκ
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  set v := c' * √(Real.log N)
  set q := (gaussianReal 0 1).real (Ici v)
  have hq : (gaussianReal 0 1).real (Iio v) = 1 - q := by
    rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
  calc _ ≤ (Measure.pi fun _ : κ ↦ gaussianReal 0 1).real (Set.pi univ fun _ ↦ Iio v) :=
        measureReal_mono fun z hz i _ ↦ (hz i).trans_le
          (mul_le_mul_of_nonneg_right hcc' (Real.sqrt_nonneg _))
    _ = ((gaussianReal 0 1).real (Iio v)) ^ N := by
        simp [measureReal_def, Measure.pi_pi, hκ]
    _ ≤ Real.exp (-q) ^ N := by
        rw [hq]
        gcongr
        · exact sub_nonneg.2 measureReal_le_one
        · exact Real.one_sub_le_exp_neg q
    _ = Real.exp (-(N * q)) := by rw [← Real.exp_natCast_mul, mul_neg]
    _ ≤ _ := by
        gcongr
        calc (N : ℝ) ^ (1 - a) = N * (N : ℝ) ^ (-a) := by
              rw [sub_eq_add_neg, Real.rpow_add hN0', Real.rpow_one]
          _ ≤ N * q := by gcongr

/-- `∑ exp (-N ^ b) < ∞` for `b > 0`. -/
theorem summable_exp_neg_natCast_rpow {b : ℝ} (hb : 0 < b) :
    Summable fun N : ℕ ↦ Real.exp (-(N : ℝ) ^ b) := by
  have h := ((isLittleO_exp_neg_mul_rpow_atTop one_pos (-2 / b)).comp_tendsto
    (tendsto_rpow_atTop hb)).comp_tendsto tendsto_natCast_atTop_atTop
  refine summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1))
    (h.congr (fun N ↦ ?_) fun N ↦ ?_).isBigO
  · simp
  · simp only [Function.comp_apply]
    rw [← Real.rpow_mul (Nat.cast_nonneg N), mul_div_cancel₀ _ hb.ne']

/-- **Almost surely the maximum is at least `c √(log |κ n|)`** for all large `n`, if `c < √2` and
the sizes `|κ n|` grow so fast that `∑ exp (-|κ n| ^ b) < ∞` for each `b > 0`. By
`summable_exp_neg_natCast_rpow`, `|κ n| = n` is enough. The vectors `Y n` of independent standard
Gaussian variables may depend on each other in any way. -/
theorem ae_eventually_exists_le_of_hasLaw_pi_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {κ : ℕ → Type*} [∀ n, Fintype (κ n)] {Y : (n : ℕ) → Ω → κ n → ℝ}
    (hY : ∀ᶠ n in atTop, HasLaw (Y n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hsum : ∀ b : ℝ, 0 < b → Summable fun n ↦ Real.exp (-(Fintype.card (κ n) : ℝ) ^ b)) {c : ℝ}
    (hc : c < √2) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ i, c * √(Real.log (Fintype.card (κ n))) ≤ Y n ω i := by
  obtain ⟨b, hb, hle⟩ := exists_measureReal_pi_gaussianReal_forall_lt_le hc
  have hκ : Tendsto (fun n ↦ Fintype.card (κ n)) atTop atTop := by
    have h := (hsum 1 one_pos).tendsto_atTop_zero
    simp only [Real.rpow_one] at h
    exact tendsto_natCast_atTop_iff.1
      (tendsto_neg_atBot_iff.1 (Real.tendsto_exp_comp_nhds_zero.1 h))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hY.and (hκ.eventually hle))
  have hle' (n : ℕ) : P {ω | ∀ i, Y (n + N₀) ω i < c * √(Real.log (Fintype.card (κ (n + N₀))))} ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card (κ (n + N₀)) : ℝ) ^ b)) := by
    obtain ⟨hlaw, hbound⟩ := hN₀ _ (Nat.le_add_left N₀ n)
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hbound (κ (n + N₀)) rfl))
    rw [ofReal_measureReal, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable (by measurability)]
    rfl
  have hfin := ((summable_nat_add_iff N₀).2 (hsum b hb)).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hfin (tsum_le_tsum hle'))]
    with ω hω
  refine (tendsto_sub_atTop_nat N₀).eventually hω |>.and (eventually_ge_atTop N₀) |>.mono ?_
  rintro n ⟨hn, hnN⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hnN
  rw [Nat.add_sub_cancel] at hn
  simpa using hn

end ProbabilityTheory
