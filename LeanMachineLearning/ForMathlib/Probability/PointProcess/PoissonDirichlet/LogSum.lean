/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.Transform
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RestrictPartition
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# The logarithm of the total mass of the ζ-Poisson process

Integrability of `log ∑_{x ∈ Π} x`, the input of Lemma 2.2. The positive part is controlled by
Lemma 2.1 (`x ↦ log x ≤ x ^ a / a`); the negative part by a polynomial lower tail,
`ℙ(∑ x < s) ≤ s ^ ζ`, which comes from the Poisson law of the number of atoms above `s`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open TauCeti.Probability (zetaIntensity zetaIntensity_Ioi)
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- `exp (-s ^ (-ζ)) ≤ s ^ ζ`: the probability that a Poisson process with intensity
`ζ x ^ (-1 - ζ) dx` has no point above `s` is at most `s ^ ζ`. -/
theorem _root_.Real.exp_neg_rpow_neg_le {s : ℝ} (hs : 0 < s) (ζ : ℝ) :
    Real.exp (-s ^ (-ζ)) ≤ s ^ ζ := by
  have hpos : 0 < s ^ (-ζ) := Real.rpow_pos_of_pos hs _
  calc Real.exp (-s ^ (-ζ)) = (Real.exp (s ^ (-ζ)))⁻¹ := Real.exp_neg _
    _ ≤ (s ^ (-ζ))⁻¹ := inv_anti₀ hpos (by linarith [Real.add_one_le_exp (s ^ (-ζ))])
    _ = s ^ ζ := by rw [Real.rpow_neg hs.le, inv_inv]

/-- If the total mass `∑ x` is below `s`, then no atom exceeds `s`: `M (Ioi s) < 1`.  No sign
condition on `s` is needed: for `s ≤ 0` the hypothesis is false. -/
theorem measure_Ioi_lt_one_of_lintegral_lt {M : Measure ℝ} {s : ℝ}
    (h : ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂M < ENNReal.ofReal s) : M (Ioi s) < 1 := by
  rcases le_or_gt s 0 with hs | hs
  · simp [ENNReal.ofReal_eq_zero.2 hs] at h
  by_contra hM
  push Not at hM
  have h1 : ENNReal.ofReal s * M (Ioi s) ≤ ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂M := by
    refine le_trans (mul_le_mul_right ?_ _)
      (mul_meas_ge_le_lintegral (μ := M.restrict (Ioi 0)) ENNReal.measurable_ofReal
        (ENNReal.ofReal s))
    rw [Measure.restrict_apply (measurableSet_le measurable_const ENNReal.measurable_ofReal)]
    exact measure_mono fun x hx => ⟨ENNReal.ofReal_le_ofReal (mem_Ioi.1 hx).le, lt_trans hs hx⟩
  have : ENNReal.ofReal s ≤ ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂M :=
    le_trans (le_mul_of_one_le_right bot_le hM) h1
  exact absurd h (not_lt.2 this)

/-- **Negative moments from a polynomial lower tail.** If `ℙ(T < s) ≤ s ^ ζ` for all `s > 0`, then
`T ^ (-a)` is integrable for `0 < a < ζ` (with `T` read as `0` where it is infinite).  The measure
need only be finite. -/
theorem lintegral_ofReal_toReal_rpow_neg_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : Ω → ℝ≥0∞} (hT : AEMeasurable T P) {ζ a : ℝ} (ha0 : 0 < a)
    (haζ : a < ζ)
    (htail : ∀ s : ℝ, 0 < s → P {ω | T ω < ENNReal.ofReal s} ≤ ENNReal.ofReal (s ^ ζ)) :
    ∫⁻ ω, ENNReal.ofReal ((T ω).toReal ^ (-a)) ∂P < ∞ := by
  have hf : AEMeasurable (fun ω => (T ω).toReal ^ (-a)) P := hT.ennreal_toReal.pow_const _
  rw [lintegral_eq_lintegral_meas_lt P (Filter.Eventually.of_forall fun ω =>
    Real.rpow_nonneg ENNReal.toReal_nonneg _) hf]
  -- the tail bound `ℙ(t < f) ≤ t ^ (-ζ/a)`, whose exponent is below `-1`
  have hbound : ∀ t : ℝ, 0 < t →
      P {ω | t < (T ω).toReal ^ (-a)} ≤ ENNReal.ofReal (t ^ (-(ζ / a))) := by
    intro t ht
    have hsub : {ω | t < (T ω).toReal ^ (-a)} ⊆
        {ω | T ω < ENNReal.ofReal (t ^ (-1 / a))} := by
      intro ω hω
      have hω : t < (T ω).toReal ^ (-a) := hω
      have hz : 0 < (T ω).toReal := by
        rcases (ENNReal.toReal_nonneg (a := T ω)).eq_or_lt with h0 | h0
        · rw [← h0, Real.zero_rpow (by linarith)] at hω; linarith
        · exact h0
      have hTne : T ω ≠ ∞ := fun h => by simp [h] at hz
      have hlt : (T ω).toReal < t ^ (-1 / a) := (Real.rpow_neg_lt_iff hz ht ha0).1 hω
      change T ω < _
      rw [← ENNReal.ofReal_toReal hTne]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos ht _)).2 hlt
    refine (measure_mono hsub).trans ((htail _ (Real.rpow_pos_of_pos ht _)).trans ?_)
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [← Real.rpow_mul ht.le]
    congr 1
    field_simp
  have hone : ∀ t : ℝ, P {ω | t < (T ω).toReal ^ (-a)} ≤ P univ := fun t =>
    measure_mono (subset_univ _)
  calc ∫⁻ t in Ioi (0 : ℝ), P {ω | t < (T ω).toReal ^ (-a)}
      ≤ (∫⁻ t in Ioc (0 : ℝ) 1, P univ) +
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(ζ / a))) := by
        rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi
          (Ioc_disjoint_Ioi le_rfl)]
        refine add_le_add (lintegral_mono fun t => hone t) ?_
        exact setLIntegral_mono' measurableSet_Ioi fun t ht =>
          hbound t (lt_trans zero_lt_one ht)
    _ < ∞ := by
        refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
        · simp
        · exact (integrableOn_Ioi_rpow_of_lt (neg_lt_neg ((one_lt_div ha0).2 haζ))
            zero_lt_one).lintegral_lt_top

/-- **`L^p` integrability of the logarithm of the total mass.** If `ℙ(T < s) ≤ s ^ ζ` for all
`s > 0` and `T ^ (p * a)` is integrable for some `0 < a` with `p * a < ζ` (and `1 ≤ p`), then
`log T` is in `L^p`. The measure need only be finite. -/
theorem memLp_log_toReal_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : Ω → ℝ≥0∞} (hT : AEMeasurable T P) {ζ a : ℝ} {p : ℝ≥0}
    (hp : 1 ≤ p) (ha0 : 0 < a) (haζ : (p : ℝ) * a < ζ)
    (htail : ∀ s : ℝ, 0 < s → P {ω | T ω < ENNReal.ofReal s} ≤ ENNReal.ofReal (s ^ ζ))
    (hpos : Integrable (fun ω => (T ω).toReal ^ ((p : ℝ) * a)) P) :
    MemLp (fun ω => Real.log (T ω).toReal) p P := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans_le hp
  have hTr := hT.ennreal_toReal
  have hneg : Integrable (fun ω => (T ω).toReal ^ (-((p : ℝ) * a))) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hTr.pow_const _).aestronglyMeasurable
      (.of_forall fun ω => Real.rpow_nonneg ENNReal.toReal_nonneg _)).1
      (lintegral_ofReal_toReal_rpow_neg_lt_top hT (mul_pos hp0 ha0) haζ htail).ne
  -- a power of `T` is in `L ^ p` if its `p`-th power is integrable
  have hLp {b : ℝ} (hb : Integrable (fun ω => (T ω).toReal ^ (b * p)) P) :
      MemLp (fun ω => (T ω).toReal ^ b) p P := by
    refine (integrable_norm_rpow_iff (hTr.pow_const b).aestronglyMeasurable
      (by exact_mod_cast hp0.ne') ENNReal.coe_ne_top).1 (hb.congr (.of_forall fun ω => ?_))
    simp only [ENNReal.coe_toReal, Real.rpow_mul ENNReal.toReal_nonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := T ω)) b)]
  refine (((hLp (b := a) (by rwa [mul_comm])).add (hLp (b := -a) (by
    rwa [neg_mul, mul_comm a]))).const_mul a⁻¹).mono' (Real.measurable_log.comp_aemeasurable
      hTr).aestronglyMeasurable (.of_forall fun ω => ?_)
  exact (Real.abs_log_le_rpow_add_rpow_neg ENNReal.toReal_nonneg ha0).trans_eq (div_eq_inv_mul _ _)

/-- **Integrability of the logarithm of the total mass.** If `ℙ(T < s) ≤ s ^ ζ` for all `s > 0` and
`T ^ a` is integrable for some `0 < a < ζ`, then `log T` is integrable.  The measure need only be
finite. -/
theorem integrable_log_toReal_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : Ω → ℝ≥0∞} (hT : AEMeasurable T P) {ζ a : ℝ} (ha0 : 0 < a)
    (haζ : a < ζ)
    (htail : ∀ s : ℝ, 0 < s → P {ω | T ω < ENNReal.ofReal s} ≤ ENNReal.ofReal (s ^ ζ))
    (hpos : Integrable (fun ω => (T ω).toReal ^ a) P) :
    Integrable (fun ω => Real.log (T ω).toReal) P :=
  (memLp_one_iff_integrable).1 (memLp_log_toReal_of_tail hT (p := 1) le_rfl ha0
    (by simpa using haζ) htail (by simpa using hpos))

/-- **Square integrability of the logarithm of the total mass.** If `ℙ(T < s) ≤ s ^ ζ` for all
`s > 0` and `T ^ (2 a)` is integrable for some `0 < a` with `2 a < ζ`, then `log T` is in `L²`.
The measure need only be finite. -/
theorem memLp_two_log_toReal_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : Ω → ℝ≥0∞} (hT : AEMeasurable T P) {ζ a : ℝ} (ha0 : 0 < a)
    (haζ : 2 * a < ζ)
    (htail : ∀ s : ℝ, 0 < s → P {ω | T ω < ENNReal.ofReal s} ≤ ENNReal.ofReal (s ^ ζ))
    (hpos : Integrable (fun ω => (T ω).toReal ^ (2 * a)) P) :
    MemLp (fun ω => Real.log (T ω).toReal) 2 P :=
  memLp_log_toReal_of_tail hT (p := 2) one_le_two ha0 (by simpa using haζ) htail
    (by simpa using hpos)

section BlockModel

variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] {P : Measure Ω} {ζ : ℝ}
  {M : Ω → Measure ℝ} (ν : ι → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0)
  {B : ι → Ω → ℕ × (ℕ → ℝ)}

/-- **Lower tail of the total mass.** For the ζ-Poisson counting measure,
`ℙ(∑_{x ∈ Π} x < s) ≤ s ^ ζ`: if the total mass is below `s`, there is no atom above `s`, which has
probability `exp (-s ^ (-ζ)) ≤ s ^ ζ`. -/
theorem measure_lintegral_lt_le_of_blocks (hζ0 : 0 < ζ) (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : zetaIntensity ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    (hM : ∀ ω, M ω = poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l))
    {s : ℝ} (hs : 0 < s) :
    P {ω | ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω) < ENNReal.ofReal s} ≤
      ENNReal.ofReal (s ^ ζ) := by
  have hfin : zetaIntensity ζ (Ioi s) ≠ ∞ := by
    rw [zetaIntensity_Ioi hζ0 hs]; exact ENNReal.ofReal_ne_top
  have hL := (iIndepFun_hasLaw_poissonCountingMeasure_apply (κ := Unit) ν r hB hlaw hμ hM
    (A := fun _ => Ioi s) (fun _ => measurableSet_Ioi)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)).1 ()
  simp only [hfin, ↓reduceIte] at hL
  set lam : ℝ≥0 := (zetaIntensity ζ (Ioi s)).toNNReal with hlam
  have hlamval : (lam : ℝ) = s ^ (-ζ) := by
    rw [hlam, zetaIntensity_Ioi hζ0 hs]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg hs.le _)
  have hsub : {ω | ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω) < ENNReal.ofReal s} ⊆
      {ω | M ω (Ioi s) < 1} := fun ω hω => measure_Ioi_lt_one_of_lintegral_lt hω
  refine (measure_mono hsub).trans ?_
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {x | x < 1} = {0} := by
    ext n; simp [Nat.cast_lt_one]
  have h1 : P {ω | M ω (Ioi s) < 1} = ENNReal.ofReal (Real.exp (-(lam : ℝ))) := by
    have hm : MeasurableSet {x : ℝ≥0∞ | x < 1} := measurableSet_Iio
    rw [hL.measure_eq hm, Measure.map_apply (measurable_of_countable _) hm, hpre,
      poissonMeasure_singleton]
    simp
  rw [h1]
  refine ENNReal.ofReal_le_ofReal ?_
  exact hlamval ▸ Real.exp_neg_rpow_neg_le hs ζ

/-- **`log ∑_{x ∈ Π} x` is in `L^p`** (for every `1 ≤ p < ∞`) for the ζ-Poisson counting measure
built from blocks. -/
theorem memLp_log_lintegral_of_blocks (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : zetaIntensity ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    (hM : ∀ ω, M ω = poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l))
    {p : ℝ≥0} (hp : 1 ≤ p) :
    MemLp (fun ω => Real.log (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)).toReal) p P := by
  have := hB.isProbabilityMeasure
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans_le hp)
  have hMm : AEMeasurable M P := funext hM ▸ aemeasurable_poissonCountingMeasure_of_hasLaw hlaw
  have hpa : (p : ℝ) * (ζ / (2 * (p : ℝ))) = ζ / 2 := by field_simp
  refine memLp_log_toReal_of_tail
    ((Measure.measurable_lintegral_restrict measurableSet_Ioi
      ENNReal.measurable_ofReal).comp_aemeasurable hMm) hp (a := ζ / (2 * (p : ℝ)))
    (by positivity) (by rw [hpa]; linarith)
    (fun s hs => measure_lintegral_lt_le_of_blocks ν r hζ0 hB hlaw hμ hM hs) ?_
  rw [hpa]
  exact (integral_poisson_sum_rpow_le_of_blocks ν r (half_pos hζ0) (by linarith) hζ1 hlaw hμ
    hM).1

/-- **`log ∑_{x ∈ Π} x` is integrable** for the ζ-Poisson counting measure built from blocks. -/
theorem integrable_log_lintegral_of_blocks (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : zetaIntensity ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    (hM : ∀ ω, M ω = poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)) :
    Integrable (fun ω => Real.log (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)).toReal) P :=
  memLp_one_iff_integrable.1 (memLp_log_lintegral_of_blocks ν r hζ0 hζ1 hB hlaw hμ hM (p := 1)
    le_rfl)

/-- **`log ∑_{x ∈ Π} x` is in `L²`** for the ζ-Poisson counting measure built from blocks. -/
theorem memLp_two_log_lintegral_of_blocks (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : zetaIntensity ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    (hM : ∀ ω, M ω = poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)) :
    MemLp (fun ω => Real.log (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)).toReal) 2 P :=
  memLp_log_lintegral_of_blocks ν r hζ0 hζ1 hB hlaw hμ hM (p := 2) one_le_two

end BlockModel

end ProbabilityTheory
