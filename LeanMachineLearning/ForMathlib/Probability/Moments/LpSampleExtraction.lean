/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.SampleExtraction
public import TauCeti.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Variance

/-!
# Extraction of a sample from functions bounded in `L^{2p}`

Let `f i`, `i ∈ ι`, be finitely many functions on a probability space, bounded by `a` in `L^{2p}`
and `ε`-separated in `L^p`, `p ≥ 1`. Then there are `r ≤ 3^16 (2a/ε)^{12p} log #ι` points and at
least half of the functions such that, on the sample, these functions are still bounded by `2a` in
`L^{2p}` and are `ε / 9`-separated in `L^{3p/2}`.

The norms on the sample are not subgaussian, but the proportions of the sample points at which two
functions differ by more than a level are. Separation in `L^p` gives such a level by Kolmogorov's
inequality (`TauCeti.lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow`), and a bound on the
proportions gives back separation in `L^{3p/2}`.

## Main results

* `MeasureTheory.exists_sample_lp_separated`
* `MeasureTheory.exists_lintegral_gt_and_tail_le_of_mass_gt_one`: the level of Lemma 7.53 need not
  exist for a measure of mass greater than `1`, which the notes do not exclude.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 7.53 and
  Proposition 7.54.
-/

public section

open Finset Real
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {u : X → ℝ} {p a ε : ℝ}

/-- **A level at which a separation is visible** ([van Handel], Lemma 7.53): if `∫ u ^ p > ε ^ p`
for a probability measure and `u ≥ 0`, then `μ {u > t}` exceeds `3 ^ (-3/2) (ε / t) ^ (3 p / 2)`
for some `t > 0`. -/
private lemma exists_level_lt_measureReal [IsProbabilityMeasure μ] (hu : ∀ x, 0 ≤ u x)
    (hp : 0 < p) (hε : 0 < ε) (h : ENNReal.ofReal (ε ^ p) < ∫⁻ x, ENNReal.ofReal (u x ^ p) ∂μ) :
    ∃ t, 0 < t ∧ (√3)⁻¹ ^ 3 * (ε / t) ^ (3 * p / 2) < μ.real {x | t < u x} := by
  by_contra! hcon
  set q : ℝ := (√3)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  set s : ℝ := 3 * p / 2 with hs
  have htail (t : ℝ) (ht : 0 < t) : μ {x | ENNReal.ofReal t < ENNReal.ofReal (u x)} ≤
      ENNReal.ofReal (t ^ (-s)) * ENNReal.ofReal (q ^ 3 * ε ^ s) := by
    have hset : {x | ENNReal.ofReal t < ENNReal.ofReal (u x)} = {x | t < u x} := by
      ext x
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le
    rw [hset, ← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hcon t ht).trans_eq ?_)
    rw [rpow_neg ht.le, div_rpow hε.le ht.le]
    ring
  have hK := TauCeti.lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow μ
    (u := fun x => ENNReal.ofReal (u x)) hp.le (show p < s by rw [hs]; linarith) htail
  have hval : ENNReal.ofReal (s / (s - p)) *
      ENNReal.ofReal (q ^ 3 * ε ^ s) ^ (p / s) = ENNReal.ofReal (ε ^ p) := by
    have h1 : s / (s - p) = 3 := by
      rw [hs]
      field_simp
      ring
    have h2 : p / s = 2 / 3 := by
      rw [hs]
      field_simp
    have h3 : (q ^ 3 * ε ^ s) ^ (p / s) = q ^ 2 * ε ^ p := by
      rw [h2, mul_rpow (by positivity) (by positivity), ← rpow_natCast q 3]
      rw [← rpow_mul hq0.le, ← rpow_mul hε.le]
      congr 1
      · rw [← rpow_natCast q 2]
        norm_num
      congr 1
      rw [hs]
      ring
    have h4 : q ^ 2 = 3⁻¹ := by rw [hq, inv_pow, sq_sqrt (by norm_num)]
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), h1, h3]
    rw [h4, ← ENNReal.ofReal_mul (by norm_num), mul_inv_cancel_left₀ three_ne_zero]
  rw [measure_univ, ENNReal.one_rpow, mul_one, hval] at hK
  refine h.not_ge (le_of_eq_of_le (lintegral_congr fun x => ?_) hK)
  rw [ENNReal.ofReal_rpow_of_nonneg (hu x) hp.le]

/-- **A level with a lower bound on its size**: if moreover `∫ u ^ (2 p) ≤ (2 a) ^ (2 p)`, then the
level `t` of `exists_level_lt_measureReal` satisfies
`(√3)⁻¹ ^ 3 (ε / 2a) ^ (2 p) < (ε / t) ^ (p / 2)`. -/
private lemma exists_level_of_moment_le [IsProbabilityMeasure μ] (hu : ∀ x, 0 ≤ u x)
    (hum : AEMeasurable u μ) (hp : 0 < p) (hε : 0 < ε) (ha : 0 < a)
    (h : ENNReal.ofReal (ε ^ p) < ∫⁻ x, ENNReal.ofReal (u x ^ p) ∂μ)
    (hb : ∫⁻ x, ENNReal.ofReal (u x ^ (2 * p)) ∂μ ≤ ENNReal.ofReal ((2 * a) ^ (2 * p))) :
    ∃ t, 0 < t ∧ (√3)⁻¹ ^ 3 * ((ε / t) ^ (p / 2)) ^ 3 < μ.real {x | t < u x} ∧
      (√3)⁻¹ ^ 3 * (ε / (2 * a)) ^ (2 * p) < (ε / t) ^ (p / 2) := by
  obtain ⟨t, ht, hlt⟩ := exists_level_lt_measureReal hu hp hε h
  set y := (ε / t) ^ (p / 2) with hy
  have hy0 : 0 < y := rpow_pos_of_pos (div_pos hε ht) _
  have hpow (n : ℕ) (e : ℝ) (he : p / 2 * n = e) : (ε / t) ^ e = y ^ n := by
    rw [hy, ← rpow_natCast, ← rpow_mul (div_pos hε ht).le, he]
  rw [hpow 3 (3 * p / 2) (by push_cast; ring)] at hlt
  refine ⟨t, ht, hlt, ?_⟩
  have hcheb : μ.real {x | t < u x} ≤ (2 * a / t) ^ (2 * p) := by
    have hM := mul_meas_ge_le_lintegral₀ (μ := μ)
      (f := fun x => ENNReal.ofReal (u x ^ (2 * p)))
      (ENNReal.measurable_ofReal.comp_aemeasurable (hum.pow_const _))
      (ENNReal.ofReal (t ^ (2 * p)))
    have hsub : {x | t < u x} ⊆
        {x | ENNReal.ofReal (t ^ (2 * p)) ≤ ENNReal.ofReal (u x ^ (2 * p))} := fun x hx =>
      ENNReal.ofReal_le_ofReal (rpow_le_rpow ht.le (le_of_lt hx) (by positivity))
    have h1 := (mul_le_mul_right (measure_mono hsub) _).trans (hM.trans hb)
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity), mul_comm] at h1
    rw [div_rpow (by positivity) ht.le, le_div_iff₀ (rpow_pos_of_pos ht _)]
    exact h1
  have hsplit : (2 * a / t) ^ (2 * p) = y ^ 4 / (ε / (2 * a)) ^ (2 * p) := by
    have h2a : (2 * a / t) = (ε / t) / (ε / (2 * a)) := by field_simp
    rw [h2a, div_rpow (div_pos hε ht).le (by positivity), hpow 4 (2 * p) (by push_cast; ring)]
  have h2 := hlt.trans_le (hcheb.trans_eq hsplit)
  rw [lt_div_iff₀ (by positivity)] at h2
  refine lt_of_mul_lt_mul_left (a := y ^ 3) ?_ (by positivity)
  calc y ^ 3 * ((√3)⁻¹ ^ 3 * (ε / (2 * a)) ^ (2 * p))
      = (√3)⁻¹ ^ 3 * y ^ 3 * (ε / (2 * a)) ^ (2 * p) := by ring
    _ < y ^ 4 := h2
    _ = y ^ 3 * y := pow_succ y 3

variable {E ι : Type*} [SeminormedAddCommGroup E] {f : ι → X → E}

/-- Two functions bounded by `a` in `L^{2p}` differ by at most `2 a` there. -/
private lemma lintegral_norm_sub_rpow_le (hp : 1 ≤ p) (ha : 0 ≤ a) {g h : X → E}
    (hg : AEStronglyMeasurable g μ)
    (hgb : ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ (2 * p)) ∂μ ≤ ENNReal.ofReal (a ^ (2 * p)))
    (hhb : ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ (2 * p)) ∂μ ≤ ENNReal.ofReal (a ^ (2 * p))) :
    ∫⁻ x, ENNReal.ofReal (‖g x - h x‖ ^ (2 * p)) ∂μ ≤ ENNReal.ofReal ((2 * a) ^ (2 * p)) := by
  set q := 2 * p with hq
  have hq1 : 1 ≤ q := by linarith
  have hpt (x : X) : ENNReal.ofReal (‖g x - h x‖ ^ q) ≤ ENNReal.ofReal (2 ^ (q - 1)) *
      (ENNReal.ofReal (‖g x‖ ^ q) + ENNReal.ofReal (‖h x‖ ^ q)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal
      ((rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) (by positivity)).trans ?_)
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow ‖g x‖₊ ‖h x‖₊ hq1
    exact_mod_cast h
  have hmg : AEMeasurable (fun x => ENNReal.ofReal (‖g x‖ ^ q)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hg.norm.aemeasurable.pow_const _)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmg]
  refine (mul_le_mul_right (add_le_add hgb hhb) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← two_mul]
  rw [← mul_assoc, mul_rpow two_pos.le ha]
  nth_rw 2 [← rpow_one (2 : ℝ)]
  rw [← rpow_add two_pos, sub_add_cancel]

/-- A function bounded in `L^{2p}` on the space is, with probability at least `3 / 4`, bounded by
twice as much on a sample. -/
private lemma measureReal_pi_lt_sum_norm_rpow_le [IsProbabilityMeasure μ] (hp : 1 ≤ p)
    (ha : 0 < a) {g : X → E} (hg : AEStronglyMeasurable g μ)
    (hgb : ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ (2 * p)) ∂μ ≤ ENNReal.ofReal (a ^ (2 * p)))
    {r : ℕ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin r => μ).real {x | (2 * a) ^ (2 * p) * r < ∑ k, ‖g (x k)‖ ^ (2 * p)} ≤
      1 / 4 := by
  set ν := Measure.pi fun _ : Fin r => μ
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  set c := (2 * a) ^ (2 * p) * r with hc
  have hc0 : 0 < c := by positivity
  have hm (k : Fin r) :
      AEMeasurable (fun x : Fin r → X => ENNReal.ofReal (‖g (x k)‖ ^ (2 * p))) ν :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (hg.norm.aemeasurable.pow_const _)).comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin r => μ) k).quasiMeasurePreserving
  have hint : ∫⁻ x, ∑ k, ENNReal.ofReal (‖g (x k)‖ ^ (2 * p)) ∂ν ≤
      ENNReal.ofReal (a ^ (2 * p) * r) := by
    rw [lintegral_finsetSum' _ fun k _ => hm k]
    refine (sum_le_card_nsmul _ _ (ENNReal.ofReal (a ^ (2 * p))) fun k _ => ?_).trans_eq ?_
    · have hmp := measurePreserving_eval (fun _ : Fin r => μ) k
      refine le_of_eq_of_le (Eq.symm ?_) hgb
      conv_lhs => rw [← hmp.map_eq]
      refine lintegral_map' ?_ hmp.measurable.aemeasurable
      rw [hmp.map_eq]
      exact ENNReal.measurable_ofReal.comp_aemeasurable (hg.norm.aemeasurable.pow_const _)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hsub : {x : Fin r → X | c < ∑ k, ‖g (x k)‖ ^ (2 * p)} ⊆
      {x | ENNReal.ofReal c ≤ ∑ k, ENNReal.ofReal (‖g (x k)‖ ^ (2 * p))} := fun x hx => by
    change ENNReal.ofReal c ≤ _
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
  have h := (mul_le_mul_right (measure_mono hsub) _).trans
    ((mul_meas_ge_le_lintegral₀ (Finset.aemeasurable_fun_sum _ fun k _ => hm k) _).trans hint)
  rw [← ofReal_measureReal, ← ENNReal.ofReal_mul hc0.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [hc, mul_right_comm] at h
  have h' : (2 * a) ^ (2 * p) * ν.real {x | c < ∑ k, ‖g (x k)‖ ^ (2 * p)} ≤ a ^ (2 * p) :=
    le_of_mul_le_mul_right h hrR
  have h4 : 4 * a ^ (2 * p) ≤ (2 * a) ^ (2 * p) := by
    rw [mul_rpow two_pos.le ha.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans (by norm_num) (rpow_le_rpow_of_exponent_le one_le_two
      (show (2 : ℝ) ≤ 2 * p by linarith))
  have h5 := (mul_le_mul_of_nonneg_right h4 measureReal_nonneg).trans h'
  have ha0 : 0 < a ^ (2 * p) := rpow_pos_of_pos ha _
  rw [le_div_iff₀' four_pos]
  refine le_of_mul_le_mul_right ?_ ha0
  linarith only [h5]

/-- With probability at least `1 / 2`, a sample keeps the `L^{2p}` bound for at least half of a
finite family. -/
private lemma measureReal_pi_half_lt_card_le [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι]
    (hp : 1 ≤ p) (ha : 0 < a) (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (hb : ∀ i, ∫⁻ x, ENNReal.ofReal (‖f i x‖ ^ (2 * p)) ∂μ ≤ ENNReal.ofReal (a ^ (2 * p)))
    {r : ℕ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin r => μ).real {x | Fintype.card ι <
      2 * #{i | (2 * a) ^ (2 * p) * r < ∑ k, ‖f i (x k)‖ ^ (2 * p)}} ≤ 1 / 2 := by
  set ν := Measure.pi fun _ : Fin r => μ
  set B : ι → Set (Fin r → X) :=
    fun i => {x | (2 * a) ^ (2 * p) * r < ∑ k, ‖f i (x k)‖ ^ (2 * p)} with hB
  have hBm (i : ι) : NullMeasurableSet (B i) ν := by
    refine nullMeasurableSet_lt aemeasurable_const (Finset.aemeasurable_fun_sum _ fun k _ => ?_)
    exact ((hm i).norm.aemeasurable.pow_const _).comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin r => μ) k).quasiMeasurePreserving
  set Z : (Fin r → X) → ℝ := fun x => ∑ i, (B i).indicator 1 x with hZ
  have hZi (i : ι) : Integrable ((B i).indicator (1 : (Fin r → X) → ℝ)) ν :=
    (integrable_const 1).indicator₀ (hBm i)
  have hZint : ∫ x, Z x ∂ν ≤ Fintype.card ι * (1 / 4) := by
    rw [hZ, integral_finsetSum _ fun i _ => hZi i]
    refine (sum_le_card_nsmul _ _ (1 / 4 : ℝ) fun i _ => ?_).trans_eq (by simp)
    rw [integral_indicator₀ (hBm i)]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    exact measureReal_pi_lt_sum_norm_rpow_le hp ha (hm i) (hb i) hr
  have hcount (x : Fin r → X) : Z x = #{i | x ∈ B i} := by
    rw [hZ, card_filter]
    push_cast
    exact sum_congr rfl fun i _ => by simp [Set.indicator_apply]
  have hsub : {x | Fintype.card ι < 2 * #{i | x ∈ B i}} ⊆ {x | (Fintype.card ι : ℝ) / 2 ≤ Z x} :=
    fun x hx => by
      change (Fintype.card ι : ℝ) / 2 ≤ Z x
      rw [hcount, div_le_iff₀' two_pos]
      exact_mod_cast le_of_lt hx
  have hm0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := ν) (f := Z)
    (ae_of_all _ fun x => sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    (integrable_finsetSum _ fun i _ => hZi i) (Fintype.card ι / 2)
  have h := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := ν) hsub)
    (by positivity : (0 : ℝ) ≤ Fintype.card ι / 2)).trans (hMarkov.trans hZint)
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (by positivity : (0 : ℝ) < Fintype.card ι / 2)
  ring

/-- Separation on the sample from the proportion of the sample points above a level. -/
private lemma lt_sum_rpow_of_lt_sum_indicator {r : ℕ} {t ε p : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    (ht : 0 < t) (hr : 0 < r) {v : Fin r → ℝ} (hv : ∀ k, 0 ≤ v k)
    (h : (√3)⁻¹ ^ 4 * ((ε / t) ^ (p / 2)) ^ 3 * r < ∑ k, {k | t < v k}.indicator 1 k) :
    (ε / 9) ^ (3 * p / 2) * r < ∑ k, v k ^ (3 * p / 2) := by
  set s := 3 * p / 2 with hs
  have hs0 : 0 < s := by positivity
  have hcube : ((ε / t) ^ (p / 2)) ^ 3 = ε ^ s / t ^ s := by
    rw [← rpow_natCast, ← rpow_mul (div_pos hε ht).le,
      show p / 2 * ((3 : ℕ) : ℝ) = s by rw [hs]; push_cast; ring, div_rpow hε.le ht.le]
  have hle : t ^ s * ∑ k, {k | t < v k}.indicator (1 : Fin r → ℝ) k ≤ ∑ k, v k ^ s := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases hk : t < v k
    · rw [Set.indicator_of_mem (s := {k | t < v k}) hk, Pi.one_apply, mul_one]
      exact rpow_le_rpow ht.le hk.le hs0.le
    rw [Set.indicator_of_notMem (s := {k | t < v k}) hk, mul_zero]
    exact rpow_nonneg (hv k) _
  refine lt_of_le_of_lt ?_ ((mul_lt_mul_of_pos_left h (rpow_pos_of_pos ht s)).trans_le hle)
  have h9 : (9 : ℝ)⁻¹ ^ s ≤ (√3)⁻¹ ^ 4 := by
    have h4 : (√3)⁻¹ ^ 4 = (9 : ℝ)⁻¹ := by
      rw [inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (by norm_num)]
      norm_num
    rw [h4]
    nth_rw 2 [← rpow_one (9 : ℝ)⁻¹]
    exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by rw [hs]; linarith)
  have ht' : t ^ s ≠ 0 := (rpow_pos_of_pos ht s).ne'
  rw [hcube, div_eq_mul_inv ε 9, mul_rpow hε.le (by positivity),
    show t ^ s * ((√3)⁻¹ ^ 4 * (ε ^ s / t ^ s) * r) = ε ^ s * (√3)⁻¹ ^ 4 * r by field_simp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 (by positivity))
    (Nat.cast_nonneg r)

/-- A level for `u` which exceeds its empirical threshold by a fixed gap. -/
private lemma exists_level_gap [IsProbabilityMeasure μ] (hu : ∀ x, 0 ≤ u x)
    (hum : AEMeasurable u μ) (hp : 0 < p) (hε : 0 < ε) (ha : 0 < a)
    (h : ENNReal.ofReal (ε ^ p) < ∫⁻ x, ENNReal.ofReal (u x ^ p) ∂μ)
    (hb : ∫⁻ x, ENNReal.ofReal (u x ^ (2 * p)) ∂μ ≤ ENNReal.ofReal ((2 * a) ^ (2 * p))) :
    ∃ t, 0 < t ∧ (√3)⁻¹ ^ 4 * ((ε / t) ^ (p / 2)) ^ 3 +
      (√3)⁻¹ ^ 15 * ((ε / (2 * a)) ^ (2 * p)) ^ 3 ≤ μ.real {x | t < u x} := by
  obtain ⟨t, ht, hlt, hy⟩ := exists_level_of_moment_le hu hum hp hε ha h hb
  refine ⟨t, ht, le_trans ?_ hlt.le⟩
  set y := (ε / t) ^ (p / 2) with hy'
  set z := (ε / (2 * a)) ^ (2 * p) with hz
  have hy0 : 0 ≤ y := rpow_nonneg (div_pos hε ht).le _
  have hz0 : 0 ≤ z := rpow_nonneg (by positivity) _
  set q : ℝ := (√3)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 3 / 5 := by
    rw [hq, inv_le_comm₀ (by positivity) (by norm_num), le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h6 : q ^ 15 * z ^ 3 ≤ q ^ 6 * y ^ 3 := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq0 3) hz0) hy.le 3) (pow_nonneg hq0 6))
    ring
  have h2 : q ^ 2 = 1 / 3 := by rw [hq, inv_pow, sq_sqrt (by norm_num), one_div]
  have hsum : q ^ 4 + q ^ 6 ≤ q ^ 3 := by
    have e : q ^ 4 + q ^ 6 = q ^ 3 * (q + q * q ^ 2) := by ring
    rw [e, h2]
    exact mul_le_of_le_one_right (pow_nonneg hq0 3) (by linarith only [hq1])
  have h := mul_le_mul_of_nonneg_right hsum (pow_nonneg hy0 3)
  linarith only [h, h6]

/-- The union bound over at most `m²` pairs is less than `1 / 2` for `r` large. -/
private lemma card_mul_exp_lt_half {m r : ℕ} {N : ℕ} (hm : 2 ≤ m) (hN : N ≤ m * m) (ha : 0 < a)
    (hε : 0 < ε) (hr : 2 * 3 ^ 15 * (2 * a / ε) ^ (12 * p) * log m ≤ r) :
    (N : ℝ) * exp (-2 * r * ((√3)⁻¹ ^ 15 * ((ε / (2 * a)) ^ (2 * p)) ^ 3) ^ 2 / (1 - 0) ^ 2) <
      1 / 2 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set γ := (√3)⁻¹ ^ 15 * ((ε / (2 * a)) ^ (2 * p)) ^ 3 with hγ
  have hcard : (N : ℝ) ≤ exp (2 * log m) := by
    rw [two_mul, exp_add, exp_log (by positivity)]
    exact_mod_cast hN
  have hγ2 : γ ^ 2 = (3 ^ 15)⁻¹ * ((2 * a / ε) ^ (12 * p))⁻¹ := by
    have h1 : ((√3)⁻¹ ^ 15) ^ 2 = ((3 : ℝ) ^ 15)⁻¹ := by
      rw [← pow_mul, mul_comm, pow_mul]
      rw [inv_pow, sq_sqrt (by norm_num), inv_pow]
    have h2 : (((ε / (2 * a)) ^ (2 * p)) ^ 3) ^ 2 = ((2 * a / ε) ^ (12 * p))⁻¹ := by
      rw [← pow_mul, ← rpow_natCast, ← rpow_mul (by positivity)]
      rw [← inv_rpow (by positivity), inv_div]
      congr 1
      push_cast
      ring
    rw [hγ, mul_pow, h1, h2]
  have hexp : -2 * r * γ ^ 2 / (1 - 0) ^ 2 ≤ -(4 * log m) := by
    have hX : 0 < (2 * a / ε) ^ (12 * p) := rpow_pos_of_pos (by positivity) _
    have h := mul_le_mul_of_nonneg_right hr (sq_nonneg γ)
    have e : 2 * 3 ^ 15 * (2 * a / ε) ^ (12 * p) * log m * γ ^ 2 = 2 * log m := by
      rw [hγ2]
      field_simp
    rw [e] at h
    rw [sub_zero, one_pow, div_one]
    linarith only [h]
  refine lt_of_le_of_lt (mul_le_mul hcard (exp_le_exp.2 hexp) (exp_pos _).le (exp_pos _).le) ?_
  rw [← exp_add, show 2 * log m + -(4 * log m) = -(2 * log m) by ring, exp_neg, two_mul]
  rw [exp_add, exp_log (by positivity), one_div]
  exact inv_strictAnti₀ two_pos (by nlinarith only [hm2])

/-- With probability more than `1 / 2`, a large enough sample keeps the separation of a finite
family bounded in `L^{2p}`. -/
private lemma measureReal_pi_exists_not_separated_lt [IsProbabilityMeasure μ] [Fintype ι]
    (hp : 1 ≤ p) (ha : 0 < a) (hε : 0 < ε) (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (hb : ∀ i, ∫⁻ x, ENNReal.ofReal (‖f i x‖ ^ (2 * p)) ∂μ ≤ ENNReal.ofReal (a ^ (2 * p)))
    (hsep : Pairwise fun i j =>
      ENNReal.ofReal (ε ^ p) < ∫⁻ x, ENNReal.ofReal (‖f i x - f j x‖ ^ p) ∂μ)
    (hι : 2 ≤ Fintype.card ι) {r : ℕ}
    (hr : 2 * 3 ^ 15 * (2 * a / ε) ^ (12 * p) * log (Fintype.card ι) ≤ r) :
    (Measure.pi fun _ : Fin r => μ).real {x | ∃ i j, i ≠ j ∧
      ¬(ε / 9) ^ (3 * p / 2) * r < ∑ k, ‖f i (x k) - f j (x k)‖ ^ (3 * p / 2)} < 1 / 2 := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by
    have hlog : 0 < log (Fintype.card ι) := log_pos (by exact_mod_cast hι)
    exact_mod_cast lt_of_lt_of_le
      (mul_pos (mul_pos (by norm_num) (rpow_pos_of_pos (by positivity) _)) hlog) hr
  set γ := (√3)⁻¹ ^ 15 * ((ε / (2 * a)) ^ (2 * p)) ^ 3 with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hlevel (b : ι × ι) : ∃ t, b.1 ≠ b.2 → 0 < t ∧
      (√3)⁻¹ ^ 4 * ((ε / t) ^ (p / 2)) ^ 3 + γ ≤ μ.real {x | t < ‖f b.1 x - f b.2 x‖} := by
    rcases eq_or_ne b.1 b.2 with h | h
    · exact ⟨0, fun hne => absurd h hne⟩
    obtain ⟨t, ht⟩ := exists_level_gap (μ := μ) (u := fun x => ‖f b.1 x - f b.2 x‖)
      (fun x => norm_nonneg _) ((hm _).sub (hm _)).norm.aemeasurable hp0 hε ha (hsep h)
      (lintegral_norm_sub_rpow_le hp ha.le (hm _) (hb _) (hb _))
    exact ⟨t, fun _ => ht⟩
  choose t ht using hlevel
  set A : Finset (ι × ι) := univ.offDiag with hA
  have hmem (i j : ι) : (i, j) ∈ A ↔ i ≠ j := by simp [hA]
  set S : ι × ι → Set X := fun b => {x | t b < ‖f b.1 x - f b.2 x‖}
  have hS (b : ι × ι) : NullMeasurableSet (S b) μ :=
    nullMeasurableSet_lt aemeasurable_const ((hm _).sub (hm _)).norm.aemeasurable
  have hbad := measureReal_pi_exists_sum_le_mul_le (μ := μ) (A := A) (r := r) (c := 0) (d := 1)
    (φ := fun b => (S b).indicator 1) (t := fun b => (√3)⁻¹ ^ 4 * ((ε / t b) ^ (p / 2)) ^ 3)
    (fun b _ => (aemeasurable_const.indicator₀ (hS b)))
    (fun b _ => ae_of_all _ fun x => by by_cases hx : x ∈ S b <;> simp [hx]) hγ0 fun b hbA => by
      rw [integral_indicator₀ (hS b)]
      simpa only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one] using
        (ht b ((hmem _ _).1 hbA)).2
  refine lt_of_le_of_lt (measureReal_mono fun x hx => ?_) (hbad.trans_lt
    (card_mul_exp_lt_half hι ((offDiag_card (univ : Finset ι)).trans_le (Nat.sub_le _ _)) ha hε hr))
  obtain ⟨i, j, hij, h⟩ := hx
  refine ⟨(i, j), (hmem i j).2 hij, not_lt.1 fun hlt => h ?_⟩
  exact lt_sum_rpow_of_lt_sum_indicator hp hε (ht (i, j) hij).1 hr0 (fun k => norm_nonneg _) hlt

/-- **Weak extraction** ([van Handel], Proposition 7.54): let finitely many functions, at least two,
be bounded by `a` in `L^{2p}(μ)` and pairwise more than `ε` apart in `L^p(μ)`, with `p ≥ 1` and
`ε ≤ 2 a`. Then there are `r ≤ 3 ^ 16 (2 a / ε) ^ (12 p) log #ι` points and at least half of the
functions which, averaged over the points, are bounded by `2 a` in `L^{2p}` and pairwise more than
`ε / 9` apart in `L^{3p/2}`. -/
theorem exists_sample_lp_separated [IsProbabilityMeasure μ] [Fintype ι] (hp : 1 ≤ p) (hε : 0 < ε)
    (hεa : ε ≤ 2 * a) (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (hb : ∀ i, ∫⁻ x, ENNReal.ofReal (‖f i x‖ ^ (2 * p)) ∂μ ≤ ENNReal.ofReal (a ^ (2 * p)))
    (hsep : Pairwise fun i j =>
      ENNReal.ofReal (ε ^ p) < ∫⁻ x, ENNReal.ofReal (‖f i x - f j x‖ ^ p) ∂μ)
    (hι : 2 ≤ Fintype.card ι) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ 3 ^ 16 * (2 * a / ε) ^ (12 * p) * log (Fintype.card ι) ∧
      ∃ x : Fin r → X, ∃ J : Finset ι, Fintype.card ι ≤ 2 * #J ∧
        (∀ i ∈ J, ∑ k, ‖f i (x k)‖ ^ (2 * p) ≤ (2 * a) ^ (2 * p) * r) ∧
        ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
          (ε / 9) ^ (3 * p / 2) * r < ∑ k, ‖f i (x k) - f j (x k)‖ ^ (3 * p / 2) := by
  have ha : 0 < a := by linarith
  have hm2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set Y := (2 * a / ε) ^ (12 * p) * log (Fintype.card ι) with hY
  have hX1 : 1 ≤ (2 * a / ε) ^ (12 * p) := one_le_rpow ((one_le_div hε).2 hεa) (by linarith)
  have hlog2 : (0.69 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
  have hY1 : (0.69 : ℝ) ≤ Y := by
    have h1 : log 2 ≤ log (Fintype.card ι) := log_le_log two_pos hm2
    exact (hlog2.trans_le h1).le.trans (le_mul_of_one_le_left (by linarith) hX1)
  set r := ⌈2 * 3 ^ 15 * Y⌉₊ with hr
  have hrlo : 2 * 3 ^ 15 * Y ≤ r := Nat.le_ceil _
  have hr0 : 0 < r := Nat.ceil_pos.2 (mul_pos (by norm_num) (by linarith only [hY1]))
  have hrhi : (r : ℝ) ≤ 3 ^ 16 * Y := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * 3 ^ 15 * Y from
      mul_nonneg (by norm_num) (by linarith only [hY1]))
    rw [← hr] at h
    have e : (3 : ℝ) ^ 16 * Y = 2 * 3 ^ 15 * Y + 3 ^ 15 * Y := by ring
    have h1 : (1 : ℝ) ≤ 3 ^ 15 * Y :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left hY1 (by norm_num))
    linarith only [h, e, h1]
  refine ⟨r, hr0, by rwa [mul_assoc], ?_⟩
  have h1 := measureReal_pi_half_lt_card_le hp ha hm hb hr0
  have h2 := measureReal_pi_exists_not_separated_lt hp ha hε hm hb hsep hι (r := r)
    (by rwa [mul_assoc])
  obtain ⟨x, hx1, hx2⟩ : ∃ x : Fin r → X,
      ¬Fintype.card ι < 2 * #{i | (2 * a) ^ (2 * p) * r < ∑ k, ‖f i (x k)‖ ^ (2 * p)} ∧
      ¬∃ i j, i ≠ j ∧
        ¬(ε / 9) ^ (3 * p / 2) * r < ∑ k, ‖f i (x k) - f j (x k)‖ ^ (3 * p / 2) := by
    by_contra! hcon
    have h := (measureReal_union_le (μ := Measure.pi fun _ : Fin r => μ) _ _).trans_lt
      (add_lt_add_of_le_of_lt h1 h2)
    refine h.not_ge (le_of_eq_of_le ?_ (measureReal_mono (s₁ := Set.univ) fun x _ => ?_))
    · rw [probReal_univ]
      norm_num
    refine or_iff_not_imp_left.2 fun h => ?_
    obtain ⟨i, j, hij, hle⟩ := hcon x (not_lt.1 h)
    exact ⟨i, j, hij, hle.not_gt⟩
  push Not at hx2
  refine ⟨x, univ.filter fun i => ¬(2 * a) ^ (2 * p) * r < ∑ k, ‖f i (x k)‖ ^ (2 * p), ?_,
    fun i hi => le_of_not_gt (mem_filter.1 hi).2, fun i _ j _ hij => hx2 i j hij⟩
  have h := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun i => (2 * a) ^ (2 * p) * r < ∑ k, ‖f i (x k)‖ ^ (2 * p))
  rw [card_univ] at h
  omega

/-- The notes state Lemma 7.53 for any measure space; it needs a mass at most `1`. For the measure
of mass `8` on a point and `g = 1 / 6`, `∫ |g| > 1`, but `t² μ {|g| > t} ≤ 1 / 4` at every level,
against the lemma with `p = 1`, `α = 2`, `ε = 1`. -/
theorem exists_lintegral_gt_and_tail_le_of_mass_gt_one :
    ∃ (μ : Measure Unit) (g : Unit → ℝ), IsFiniteMeasure μ ∧
      1 < ∫⁻ x, ENNReal.ofReal |g x| ∂μ ∧
      ∀ t : ℝ, 0 ≤ t → t ^ 2 * μ.real {x | t < |g x|} ≤ ((2 - 1) / 2) ^ 2 := by
  have : IsFiniteMeasure ((8 : ℝ≥0∞) • Measure.dirac ()) :=
    Measure.smul_finite _ (by norm_num)
  refine ⟨(8 : ℝ≥0∞) • Measure.dirac (), fun _ => 1 / 6, this, ?_, fun t ht => ?_⟩
  · simp only [lintegral_const, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), ← ENNReal.ofReal_ofNat 8,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_lt_ofReal]
    norm_num
  dsimp only
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  rcases lt_or_ge t (1 / 6) with h | h
  swap
  · have hset : {_x : Unit | t < 1 / 6} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx => h.not_gt hx
    rw [hset, measureReal_empty, mul_zero]
    positivity
  have hmass : ((8 : ℝ≥0∞) • Measure.dirac ()).real {_x : Unit | t < 1 / 6} ≤ 8 := by
    refine (measureReal_mono (Set.subset_univ _)).trans_eq ?_
    simp [measureReal_def]
  have h2 := pow_le_pow_left₀ ht h.le 2
  refine (mul_le_mul h2 hmass measureReal_nonneg (by positivity)).trans ?_
  norm_num

end MeasureTheory
