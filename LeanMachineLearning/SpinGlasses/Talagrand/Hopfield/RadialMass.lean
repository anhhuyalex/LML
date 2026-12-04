/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.QuadraticTilt
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LogWeightUpperBounds
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PartitionLowerBounds

/-!
# The mass of the smoothed Hopfield Gibbs measure outside the ball of radius `2 m`

Talagrand, Section 4.3, Proposition 4.3.6. With
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h) - β N ‖z‖² / 2`, `N = card ι`, `a = 1 - β (1 - m²)` and
`b = log cosh (β m + h) - β m² / 2` for a positive root `m = tanh (β m + h)`:

* `SpinGlasses.integral_exp_far_le_of_gram`: on the event (4.76) that the row Gram form is at most
  `(1 + a / 8) N ‖z‖²`, `∫_{‖z‖ ≥ 2 m} exp ψ ≤ exp (N (b - β a m² / 8)) (32 π / (N β a)) ^ (d / 2)`
  (4.79);
* `SpinGlasses.exists_const_integral_exp_far_le`: with the partition lower bound (4.71) and a small
  load `d ≤ N m⁴ / L`, `∫_{‖z‖ ≥ 2 m} exp ψ ≤ exp (-N m⁴ / 24) ∫ exp ψ`.
-/

@[expose] public section

open MeasureTheory Module Set
open scoped RealInnerProductSpace

universe u v

namespace SpinGlasses

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι]

/-- **The far-region integral (4.79).** Let `β > 0`, `h ≥ 0`, `m = tanh (β m + h) > 0`,
`a = 1 - β (1 - m²)`, `b = log cosh (β m + h) - β m² / 2`, `N = card ι > 0`, and suppose the rows
satisfy `∑ i, ⟪η i, z⟫² ≤ (1 + a / 8) N ‖z‖²` for every `z`. Then
`∫_{‖z‖ ≥ 2 m} exp ψ ≤ exp (N (b - β a m² / 8)) (32 π / (N β a)) ^ (d / 2)`, `d = dim E`. -/
theorem integral_exp_far_le_of_gram (η : ι → E) {β h m : ℝ} (hβ : 0 < β) (hh : 0 ≤ h)
    (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) (hN : 0 < Fintype.card ι)
    (hgram : ∀ z : E, ∑ i, ⟪η i, z⟫ ^ 2 ≤
      (1 + (1 - β * (1 - m ^ 2)) / 8) * Fintype.card ι * ‖z‖ ^ 2) :
    ∫ z in {z : E | 2 * m ≤ ‖z‖}, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
        β * Fintype.card ι * ‖z‖ ^ 2 / 2) ≤
      Real.exp (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 -
          β * (1 - β * (1 - m ^ 2)) * m ^ 2 / 8)) *
        (32 * Real.pi / (Fintype.card ι * β * (1 - β * (1 - m ^ 2)))) ^ ((finrank ℝ E : ℝ) / 2) := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set a : ℝ := 1 - β * (1 - m ^ 2) with ha
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity)
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ hh hm hroot)
  set c : ℝ := Fintype.card ι * β * a / 32 with hc
  have hc0 : 0 < c := by positivity
  set C : ℝ := Real.exp (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 -
    β * a * m ^ 2 / 8)) with hC
  have hmeas : MeasurableSet {z : E | 2 * m ≤ ‖z‖} := isClosed_le continuous_const
    continuous_norm |>.measurableSet
  have hint : Integrable (fun z : E => C * Real.exp (-c * ‖z‖ ^ 2)) := by
    have := integrable_exp_neg_mul_sq_norm_add_inner (E := E) hc0 0
    simpa using this.const_mul C
  rw [← integral_indicator hmeas]
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => ?_) hint (ae_of_all _ fun z => ?_)).trans ?_
  · exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z
  · by_cases hz : z ∈ {z : E | 2 * m ≤ ‖z‖}
    · rw [Set.indicator_of_mem hz]
      have hz' : 2 * m ≤ ‖z‖ := hz
      have hp := sum_log_cosh_sub_le_of_root_of_two_mul_le_norm η hβ hh hm hroot hN hz'
        (hgram z)
      show _ ≤ C * Real.exp (-c * ‖z‖ ^ 2)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4m : 4 * m ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
      have hNba : 0 ≤ Fintype.card ι * β * a := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h4m hNba]
    · rw [Set.indicator_of_notMem hz]
      positivity
  · rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hc0, hC]
    refine le_of_eq ?_
    congr 2
    rw [hc]
    field_simp

/-- Numerics of the far-mass bound: `a ≥ 2 m² / 3`, `β ≥ 1`, `12 ℓ ≤ L` and `d L ≤ N m⁴` give
`-(N β a m² / 8) + (d / 2) ℓ ≤ -(N m⁴ / 24)`. -/
private theorem neg_mul_add_le_neg_div {N m β a d L ℓ : ℝ} (hN : 0 ≤ N) (hβ : 1 ≤ β)
    (ha : 2 / 3 * m ^ 2 ≤ a) (hℓ : 0 ≤ ℓ) (hd : 0 ≤ d) (hℓL : 12 * ℓ ≤ L)
    (hdL : d * L ≤ N * m ^ 4) :
    -(N * β * a * m ^ 2 / 8) + d / 2 * ℓ ≤ -(N * m ^ 4 / 24) := by
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hβa : 2 / 3 * m ^ 2 ≤ β * a := by nlinarith [mul_nonneg (sub_nonneg.2 hβ) ha0]
  have h2 := mul_le_mul_of_nonneg_left hβa (by positivity : 0 ≤ N * m ^ 2)
  have h3 := mul_le_mul_of_nonneg_left hℓL hd
  linarith

/-- **The far mass is exponentially small (Proposition 4.3.6, deterministic part).** There is a
universal `L ≥ 1` such that for `β ≥ 1`, `h ≥ 0`, a root `m = tanh (β m + h) > 0`, rows with a
common unit direction `e` (`⟪η i, e⟫ = 1`), `N d ≤ ∑ ‖η i‖²`, `∑ ‖η i‖⁴ ≤ N d²`, the small load
`d ≤ N m⁴ / L`, and the Gram bound (4.76) `∑ i, ⟪η i, z⟫² ≤ (1 + a / 8) N ‖z‖²` for all `z`,
`∫_{‖z‖ ≥ 2 m} exp ψ ≤ exp (-N m⁴ / 24) ∫ exp ψ`, where `a = 1 - β (1 - m²)`. -/
theorem exists_const_integral_exp_far_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 1 ≤ β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m →
      Fintype.card ι * (finrank ℝ E : ℝ) ≤ ∑ i, ‖η i‖ ^ 2 →
      ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4 / L →
      (∀ z : E, ∑ i, ⟪η i, z⟫ ^ 2 ≤
        (1 + (1 - β * (1 - m ^ 2)) / 8) * Fintype.card ι * ‖z‖ ^ 2) →
      ∫ z in {z : E | 2 * m ≤ ‖z‖}, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
          β * Fintype.card ι * ‖z‖ ^ 2 / 2) ≤
        Real.exp (-(Fintype.card ι * m ^ 4 / 24)) *
          ∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
            β * Fintype.card ι * ‖z‖ ^ 2 / 2) := by
  obtain ⟨L₀, hL₀, hL₀h⟩ := exists_const_rpow_mul_exp_le_inv_two_pow_mul_sum_exp
  set ℓ : ℝ := max 0 (Real.log (16 * L₀)) with hℓ
  refine ⟨max 1 (12 * ℓ), le_max_left _ _, ?_⟩
  intro ι E _ _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot hrow2 hrow4 hα hgram
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set d : ℝ := (finrank ℝ E : ℝ) with hd
  set a : ℝ := 1 - β * (1 - m ^ 2) with ha
  have ha23 : 2 / 3 * m ^ 2 ≤ a :=
    Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha23
  set L : ℝ := max 1 (12 * ℓ) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hα' : d ≤ N * m ^ 4 := by
    refine hα.trans ?_
    rw [div_le_iff₀ hL0]
    nlinarith [mul_nonneg hNr.le (pow_nonneg hm.le 4)]
  have h71 := hL₀h η hβ0 hN hh hm he hηe hroot hrow2 hrow4 hα'
  rw [inv_two_pow_mul_sum_exp_eq η hβ0 hN (fun _ => h)] at h71
  have hfar := integral_exp_far_le_of_gram η hβ0 hh hm hroot hN hgram
  set I : ℝ := ∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
    β * Fintype.card ι * ‖z‖ ^ 2 / 2) with hI
  set b : ℝ := Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 with hb
  set p : ℝ := d / 2 with hp
  set q' : ℝ := β * N / (2 * Real.pi) with hq'
  have hq'0 : 0 < q' := by positivity
  have hX : (16 * L₀) ^ p * (L₀ * a) ^ (-p) / q' ^ p = (32 * Real.pi / (N * β * a)) ^ p := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) (by positivity),
      ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    rw [hq']
    field_simp
    ring
  have hIlow : (L₀ * a) ^ (-p) * Real.exp (N * b) / q' ^ p ≤ I := by
    rw [div_le_iff₀ (by positivity)]
    simpa [mul_comm] using h71
  have hsplit : Real.exp (N * (b - β * a * m ^ 2 / 8)) =
      Real.exp (-(N * β * a * m ^ 2 / 8)) * Real.exp (N * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hstep : ∫ z in {z : E | 2 * m ≤ ‖z‖}, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
      β * Fintype.card ι * ‖z‖ ^ 2 / 2) ≤
      Real.exp (-(N * β * a * m ^ 2 / 8)) * (16 * L₀) ^ p * I := by
    refine hfar.trans ?_
    rw [← hX, hsplit]
    calc Real.exp (-(N * β * a * m ^ 2 / 8)) * Real.exp (N * b) *
          ((16 * L₀) ^ p * (L₀ * a) ^ (-p) / q' ^ p)
        = Real.exp (-(N * β * a * m ^ 2 / 8)) * (16 * L₀) ^ p *
          ((L₀ * a) ^ (-p) * Real.exp (N * b) / q' ^ p) := by ring
      _ ≤ _ := by gcongr
  refine hstep.trans ?_
  have hlow0 : (0 : ℝ) ≤ (L₀ * a) ^ (-p) * Real.exp (N * b) / q' ^ p := by positivity
  have hIpos : 0 ≤ I := hlow0.trans hIlow
  refine mul_le_mul_of_nonneg_right ?_ hIpos
  have hpow : (16 * L₀) ^ p ≤ Real.exp (p * ℓ) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.2 (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity : (0 : ℝ) ≤ p))
  have hdL : d * L ≤ N * m ^ 4 := by
    rwa [le_div_iff₀ hL0] at hα
  have hnum := neg_mul_add_le_neg_div hNr.le hβ ha23 (le_max_left _ _) hd0 (le_max_right _ _) hdL
  calc Real.exp (-(N * β * a * m ^ 2 / 8)) * (16 * L₀) ^ p
      ≤ Real.exp (-(N * β * a * m ^ 2 / 8)) * Real.exp (p * ℓ) := by gcongr
    _ = Real.exp (-(N * β * a * m ^ 2 / 8) + p * ℓ) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(N * m ^ 4 / 24)) := Real.exp_le_exp.2 hnum

end SpinGlasses
