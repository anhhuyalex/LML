/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport
public import TauCeti.Probability.Process.EmpiricalMeasure
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantization

/-!
# Lower bounds for the approximation of a law by finitely many points

Let `μ` be a probability measure on a metric space which gives mass at most `b` to every open ball
of radius `r`. A set of `N` points is within distance `r` of at most the mass `N b`, so that every
law `ν` carried by `N` points satisfies `W_p (μ, ν) ≥ r (1 - N b) ^ (1 / p)`. If the ball of radius
`ε` has mass at most `C ε ^ d`, this gives

`W_p (μ, ν) ≥ 2 ^ (-1 / p) (2 N C) ^ (-1 / d)`.

In particular the empirical measure of `n` points is at distance at least of order `n ^ (-1 / d)`
from `μ`. This holds for every choice of the points, so no independence is needed, and it applies to
every law with a bounded density on a normed space of dimension `d`.

## Main results

* `MeasureTheory.mul_one_sub_mul_rpow_le_wassersteinQuantizationError`: the bound at one radius.
* `MeasureTheory.rpow_mul_rpow_le_wassersteinQuantizationError`: the bound by the dimension.
* `MeasureTheory.rpow_mul_rpow_le_wassersteinEDist_empiricalFiniteMeasure`: any sample.
* `MeasureTheory.measure_eball_le_of_le_smul_addHaar`: laws with a bounded density.
* `MeasureTheory.mul_one_sub_mul_le_lintegral_iInf_edist`: the mean distance of a point to the
  nearest of `n` random points.

## References

* R. van Handel, *Probability in High Dimension*, Problem 5.11(e), (f).
-/

public section

open Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] {μ : Measure X} {p r b : ℝ≥0∞}

/-- The points at distance less than `r` from a finite set have mass at most `#s b`, if every ball
of radius `r` has mass at most `b`. -/
theorem measure_infEDist_lt_le_card_mul (hb : ∀ y, μ (eball y r) ≤ b) (s : Finset X) :
    μ {x | infEDist x (s : Set X) < r} ≤ s.card * b := by
  have hsub : {x | infEDist x (s : Set X) < r} ⊆ ⋃ y ∈ s, eball y r := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := infEDist_lt_iff.1 hx
    exact mem_iUnion₂.2 ⟨y, hy, hxy⟩
  calc _ ≤ ∑ y ∈ s, μ (eball y r) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _y ∈ s, b := Finset.sum_le_sum fun y _ ↦ hb y
    _ = s.card * b := by rw [Finset.sum_const, nsmul_eq_mul]

variable [OpensMeasurableSpace X] [IsProbabilityMeasure μ] {N : ℕ}

/-- **Quantization lower bound at one radius**: if every ball of radius `r` has mass at most `b`,
then a law carried by `N` points has `W_p`-distance at least `r (1 - N b) ^ (1 / p)` from `μ`. -/
theorem mul_one_sub_mul_rpow_le_wassersteinQuantizationError (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hb : ∀ y, μ (eball y r) ≤ b) :
    r * (1 - N * b) ^ (1 / p.toReal) ≤ wassersteinQuantizationError p N μ := by
  refine le_wassersteinQuantizationError fun ν _ ⟨s, hs, hν⟩ ↦ ?_
  refine le_trans ?_ (eLpNorm_infEDist_le_wassersteinEDist (s := (s : Set X)) (mem_ae_iff.2 hν) p)
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hfar : 1 - N * b ≤ μ {x | r ≤ ‖infEDist x (s : Set X)‖ₑ} := by
    refine tsub_le_iff_left.2 ?_
    rw [← measure_univ (μ := μ), ← union_compl_self {x | infEDist x (s : Set X) < r}]
    refine (measure_union_le _ _).trans (add_le_add ?_ (measure_mono fun x hx ↦ ?_))
    · refine (measure_infEDist_lt_le_card_mul hb s).trans ?_
      gcongr
    · simpa using hx
  have h := mul_meas_ge_le_pow_eLpNorm' μ hp0 hp (f := fun x ↦ infEDist x (s : Set X)) r
  calc _ = (r ^ p.toReal * (1 - N * b)) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp'.ne', ENNReal.rpow_one]
    _ ≤ (eLpNorm (fun x ↦ infEDist x (s : Set X)) p μ ^ p.toReal) ^ (1 / p.toReal) := by
        gcongr
        exact (mul_le_mul_right hfar _).trans h
    _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp'.ne', ENNReal.rpow_one]

/-- **Quantization lower bound by the dimension**: if every ball of radius `ε` has mass at most
`C ε ^ d`, then a law carried by `N` points has `W_p`-distance at least
`(2 N C) ^ (-1 / d) 2 ^ (-1 / p)` from `μ`. -/
theorem rpow_mul_rpow_le_wassersteinQuantizationError (hp0 : p ≠ 0) (hp : p ≠ ∞) {C : ℝ≥0∞}
    {d : ℝ} (hd : 0 < d) (hC : ∀ (y : X) (ε : ℝ≥0), μ (eball y ε) ≤ C * (ε : ℝ≥0∞) ^ d) :
    (2 * N * C) ^ (-d⁻¹) * 2⁻¹ ^ (1 / p.toReal) ≤ wassersteinQuantizationError p N μ := by
  refine ENNReal.mul_le_of_forall_lt fun ε hε c hc ↦ ?_
  lift ε to ℝ≥0 using hε.ne_top
  refine le_trans ?_ (mul_one_sub_mul_rpow_le_wassersteinQuantizationError hp0 hp
    fun y ↦ hC y ε)
  refine mul_le_mul_right (hc.le.trans ?_) _
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have h1 : 2 * (N * (C * (ε : ℝ≥0∞) ^ d)) ≤ 1 := by
    have h2 : (ε : ℝ≥0∞) ^ d ≤ (2 * N * C)⁻¹ := by
      refine (ENNReal.rpow_le_rpow hε.le hd.le).trans_eq ?_
      rw [← ENNReal.rpow_mul, neg_mul, inv_mul_cancel₀ hd.ne', ENNReal.rpow_neg_one]
    calc _ = 2 * N * C * (ε : ℝ≥0∞) ^ d := by ring
      _ ≤ 2 * N * C * (2 * N * C)⁻¹ := by gcongr
      _ ≤ 1 := ENNReal.mul_inv_le_one _
  have h3 : N * (C * (ε : ℝ≥0∞) ^ d) ≤ 2⁻¹ := by
    rwa [← one_div, ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top),
      mul_comm]
  calc 2⁻¹ = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
    _ ≤ _ := by gcongr

/-- **The Wasserstein law of large numbers cannot be faster than `n ^ (-1 / d)`**: if every ball
of radius `ε` has `μ`-mass at most `C ε ^ d`, then for every choice of `n` points the empirical
measure has `W_p`-distance at least `(2 n C) ^ (-1 / d) 2 ^ (-1 / p)` from `μ`. -/
theorem rpow_mul_rpow_le_wassersteinEDist_empiricalFiniteMeasure [MeasurableSingletonClass X]
    {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → X) (hp0 : p ≠ 0) (hp : p ≠ ∞) {C : ℝ≥0∞}
    {d : ℝ} (hd : 0 < d) (hC : ∀ (y : X) (ε : ℝ≥0), μ (eball y ε) ≤ C * (ε : ℝ≥0∞) ^ d) :
    (2 * Fintype.card κ * C) ^ (-d⁻¹) * 2⁻¹ ^ (1 / p.toReal) ≤
      wassersteinEDist p μ (empiricalFiniteMeasure x : Measure X) := by
  classical
  exact (rpow_mul_rpow_le_wassersteinQuantizationError hp0 hp hd hC).trans
    (wassersteinQuantizationError_le inferInstance ⟨Finset.univ.image x, Finset.card_image_le,
      mem_ae_iff.1 (ae_mem_image_empiricalFiniteMeasure x)⟩)

omit [IsProbabilityMeasure μ] in
/-- **The mean distance of a point to the nearest of `n` random points**: if every point `Y k` has
law `μ` and the ball of radius `r` around `x` has mass at most `b`, then
`E min_k d(x, Y k) ≥ r (1 - n b)`. No independence is needed. -/
theorem mul_one_sub_mul_le_lintegral_iInf_edist {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype κ] {Y : κ → Ω → X}
    (hY : ∀ k, HasLaw (Y k) μ P) {x : X} (hb : μ (eball x r) ≤ b) :
    r * (1 - Fintype.card κ * b) ≤ ∫⁻ ω, ⨅ k, edist (Y k ω) x ∂P := by
  have hnear : P (⋃ k, Y k ⁻¹' eball x r) ≤ Fintype.card κ * b := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc _ ≤ ∑ _k : κ, b := Finset.sum_le_sum fun k _ ↦ by
          rwa [← Measure.map_apply_of_aemeasurable (hY k).aemeasurable
            isOpen_eball.measurableSet, (hY k).map_eq]
      _ = _ := by simp
  have hfar : 1 - Fintype.card κ * b ≤ P (⋃ k, Y k ⁻¹' eball x r)ᶜ := by
    refine tsub_le_iff_left.2 ?_
    rw [← measure_univ (μ := P), ← union_compl_self (⋃ k, Y k ⁻¹' eball x r)]
    exact (measure_union_le _ _).trans (add_le_add_left hnear _)
  have hm : NullMeasurableSet (⋃ k, Y k ⁻¹' eball x r)ᶜ P :=
    (NullMeasurableSet.iUnion fun k ↦ (hY k).aemeasurable.nullMeasurableSet_preimage
      isOpen_eball.measurableSet).compl
  calc _ ≤ r * P (⋃ k, Y k ⁻¹' eball x r)ᶜ := by gcongr
    _ = ∫⁻ ω, (⋃ k, Y k ⁻¹' eball x r)ᶜ.indicator (fun _ ↦ r) ω ∂P := by
        rw [lintegral_indicator₀ hm, setLIntegral_const]
    _ ≤ _ := lintegral_mono (indicator_le fun ω hω ↦ le_iInf fun k ↦ by
        simpa using not_exists.1 (mt mem_iUnion.2 hω) k)

omit [IsProbabilityMeasure μ] in
/-- A measure with density at most `M` with respect to a Haar measure of a normed space of
dimension `d` gives mass at most `M λ(B(0, 1)) ε ^ d` to the balls of radius `ε`. -/
theorem measure_eball_le_of_le_smul_addHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ lam : Measure E}
    [lam.IsAddHaarMeasure] {M : ℝ≥0∞} (hμ : μ ≤ M • lam) (y : E) (ε : ℝ≥0) :
    μ (eball y ε) ≤ M * lam (ball 0 1) * (ε : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) := by
  refine (hμ _).trans ?_
  rw [smul_apply, smul_eq_mul, eball_coe]
  rcases eq_or_ne ε 0 with rfl | hε
  · simp
  · rw [Measure.addHaar_ball_of_pos _ _ (NNReal.coe_pos.2 (pos_of_ne_zero hε)), mul_assoc,
      mul_comm (lam _), ENNReal.rpow_natCast]
    rw [← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]

end MeasureTheory
