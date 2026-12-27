/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherPathHarnack
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyCoercivity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropySemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFieldUpperBound

/-!
# Lower semicontinuity of the variational value in the overlap with the teacher

The variational value `P(s)` at the overlap `s` with the teacher is lower semicontinuous at every
`s ∈ (-1, 1)`, along the overlaps at which the activation function satisfies the integrability
conditions. No regularity of the activation function and no uniform integrability is assumed.

The proof takes paths `q n` that are almost optimal at overlaps `t n → s`. The entropy bounds
`1 - ∫₀¹ q n` from below, so the comparison of the values of one path at two overlaps has an error
that tends to `0`. A subsequence of the paths converges, and the entropy is lower semicontinuous.

## Main results

* `SpinGlasses.IsMonotonePath.ae_tendsto_ite_div`: the compressed paths converge to the path.
* `SpinGlasses.lowerSemicontinuousWithinAt_teacherParisiValue`: the lower semicontinuity.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology

namespace SpinGlasses

/-! ### Two lemmas on monotone paths -/

/-- The path that is equal to `q (u / (1 - ε))` on `(0, 1 - ε)` and to `1` after that converges to
`q` almost everywhere as `ε → 0`. -/
theorem IsMonotonePath.ae_tendsto_ite_div {T : ℝ} {q : ℝ → ℝ} (hq : IsMonotonePath T q) (c : ℝ) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun ε : ℝ => if u < 1 - ε then q (u / (1 - ε)) else c) (𝓝 0) (𝓝 (q u)) := by
  have h := hq.monotoneOn.countable_not_continuousWithinAt.ae_notMem volume
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioo] with u hu hu1
  have hc : ContinuousAt q u :=
    (not_not.1 fun hn => hu ⟨hu1, hn⟩ : ContinuousWithinAt q (Ioo 0 1) u).continuousAt
      (isOpen_Ioo.mem_nhds hu1)
  have h1 : Tendsto (fun ε : ℝ => 1 - ε) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_sub 1
  have h2 : Tendsto (fun ε : ℝ => u / (1 - ε)) (𝓝 0) (𝓝 u) :=
    (tendsto_const_nhds.div h1 one_ne_zero).trans_eq (by rw [div_one])
  refine (hc.tendsto.comp h2).congr' ?_
  filter_upwards [h1.eventually_const_lt hu1.2] with ε hε
  simp [hε]

/-- The maximum of a path with a constant `R ∈ [0, 1]` is a monotone path, and its integral is not
much closer to `1`: `(1 - R) (1 - ∫₀¹ q) ≤ 1 - ∫₀¹ max q R`. -/
theorem IsMonotonePath.max_const {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) {R : ℝ}
    (hR : R ∈ Icc (0 : ℝ) 1) : IsMonotonePath 1 (fun u => max (q u) R) ∧
      (1 - R) * (1 - ∫ u in (0 : ℝ)..1, q u) ≤ 1 - ∫ u in (0 : ℝ)..1, max (q u) R := by
  have h : IsMonotonePath 1 fun u => max (q u) R :=
    ⟨fun u hu v hv huv => max_le_max_right R (hq.monotoneOn hu hv huv),
      fun u hu => ⟨hR.1.trans (le_max_right _ _), max_le (hq.mem_Icc u hu).2 hR.2⟩⟩
  refine ⟨h, ?_⟩
  have e {r : ℝ → ℝ} (hr : IsMonotonePath 1 r) :
      1 - ∫ u in (0 : ℝ)..1, r u = ∫ u in (0 : ℝ)..1, (1 - r u) := by
    rw [intervalIntegral.integral_sub (by simp) hr.intervalIntegrable]
    simp
  rw [e hq, e h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((intervalIntegrable_const.sub hq.intervalIntegrable).const_mul _)
      (intervalIntegrable_const.sub h.intervalIntegrable) fun u hu => ?_
  have h1 := hq.mem_Icc u hu
  rcases max_cases (q u) R with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2] <;>
    nlinarith [hR.1, hR.2, h1.1, h1.2]

section Teacher

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ → ℝ} {α s t ε : ℝ} {q : ℝ → ℝ}

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
local notation "atOverlap[" f ", " s "]" => fun (θ : Θ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-- The mean value of the recursion at the overlap `s` with the teacher, for the path `q`. -/
local notation "teacherEnergyValue[" ν ", " f ", " s ", " q "]" =>
  ∫ θ, monotonePathRecursion (atOverlap[f, s] θ) 1 (fun u => max ((q u - s ^ 2) / (1 - s ^ 2)) 0)
    ∂Measure.prod ν (gaussianReal 0 1)

/-- The conjugate of the field functional at the magnetization `s`. -/
local notation "conj[" s "]" => stepPathConjugate fun k ζ h => magnetizationFieldFunctional k ζ h s

/-- The path `max q (max s² t²)`, compressed to `(0, 1 - ε)` and followed by the value `1`. -/
local notation "pathAbove[" q ", " s ", " t ", " ε "]" => fun u : ℝ =>
  ite (u < 1 - ε) (max (q (u / (1 - ε))) (max (s ^ 2) (t ^ 2))) 1

/-- **The value of any path at two overlaps with the teacher.** The error depends on the path only
through its integral. -/
theorem teacherEnergyValue_sub_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hfs : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (hft : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, t])
    (hs : s ^ 2 < 1) (ht : t ^ 2 < 1) (hq : IsMonotonePath 1 q)
    (hint : ∫ u in (0 : ℝ)..1, q u < 1) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    teacherEnergyValue[ν, f, s, pathAbove[q, s, t, ε]] - ((t - s) ^ 2 + |s ^ 2 - t ^ 2|) /
      (2 * ε * ((1 - max (s ^ 2) (t ^ 2)) * (1 - ∫ u in (0 : ℝ)..1, q u))) ≤
        teacherEnergyValue[ν, f, t, q] := by
  have hR : max (s ^ 2) (t ^ 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨(sq_nonneg s).trans (le_max_left _ _), (max_lt hs ht).le⟩
  obtain ⟨h1, h2⟩ := hq.max_const hR
  have h3 : 0 < (1 - max (s ^ 2) (t ^ 2)) * (1 - ∫ u in (0 : ℝ)..1, q u) :=
    mul_pos (sub_pos.2 (max_lt hs ht)) (sub_pos.2 hint)
  have h4 := teacherEnergyValue_le_add_div_integral hf hfs hft hs ht h1
    (fun u _ => (le_max_left _ _).trans (le_max_right _ _))
    (fun u _ => (le_max_right _ _).trans (le_max_right _ _)) (sub_pos.1 (h3.trans_le h2)) hε
  have h5 := hft.integral_monotonePathRecursion_antitone (hq.max_sub_div ht) (h1.max_sub_div ht)
    fun u _ => by
      have := sub_pos.2 ht
      gcongr
      exact le_max_left _ _
  have h6 : ((t - s) ^ 2 + |s ^ 2 - t ^ 2|) / (2 * ε * (1 - ∫ u in (0 : ℝ)..1,
      max (q u) (max (s ^ 2) (t ^ 2)))) ≤ ((t - s) ^ 2 + |s ^ 2 - t ^ 2|) /
        (2 * ε * ((1 - max (s ^ 2) (t ^ 2)) * (1 - ∫ u in (0 : ℝ)..1, q u))) := by
    have := mul_pos two_pos hε.1
    gcongr
  linarith

/-- **The entropy keeps the integral of an almost optimal path away from** `1`. Let the value of the
path `q` at the overlap `t` be at most `c`, and let `C` be a bound for the mean values at the
overlap `s`. If the two overlaps are so close that `α ((t - s)² + |s² - t²|) / (1 - max s² t²)` is
at most `(1 - |t|)² / (2 π)`, then `(1 - |t|)² ≤ 2 π (c + α C + log 2) (1 - ∫₀¹ q)`. -/
private theorem sq_le_mul_one_sub_integral
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hfs : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (hft : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, t])
    (hs : s ^ 2 < 1) (ht : |t| < 1) (hα : 0 ≤ α) (hq : IsMonotonePath 1 q) {c C : ℝ}
    (hC : ∀ r, IsMonotonePath 1 r → -C ≤ teacherEnergyValue[ν, f, s, r])
    (hc : conj[t] q ≤ ((c - α * teacherEnergyValue[ν, f, t, q] : ℝ) : EReal))
    (hst : α * (((t - s) ^ 2 + |s ^ 2 - t ^ 2|) / (1 - max (s ^ 2) (t ^ 2))) ≤
      (1 - |t|) ^ 2 / (2 * Real.pi)) :
    ∫ u in (0 : ℝ)..1, q u < 1 ∧ (1 - |t|) ^ 2 ≤
      2 * Real.pi * (c + α * C + Real.log 2) * (1 - ∫ u in (0 : ℝ)..1, q u) := by
  have ht2 := (sq_lt_one_iff_abs_lt_one t).2 ht
  have hint : ∫ u in (0 : ℝ)..1, q u < 1 := by
    by_contra! h
    rw [stepPathConjugate_magnetization_eq_top ht h] at hc
    exact EReal.coe_ne_top _ (top_le_iff.1 hc)
  refine ⟨hint, ?_⟩
  set A := 1 - ∫ u in (0 : ℝ)..1, q u with hA
  have hA0 : 0 < A := sub_pos.2 hint
  have hR : 0 < 1 - max (s ^ 2) (t ^ 2) := sub_pos.2 (max_lt hs ht2)
  have hRm : max (s ^ 2) (t ^ 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨(sq_nonneg s).trans (le_max_left _ _), (max_lt hs ht2).le⟩
  have h1 := EReal.coe_le_coe_iff.1
    ((sq_div_sub_le_stepPathConjugate_magnetization ht.le hint).trans hc)
  have h2 := teacherEnergyValue_sub_le (ε := 1 / 2) hf hfs hft hs ht2 hq hint
    ⟨by norm_num, by norm_num⟩
  have h3 := hC _ ((hq.max_const hRm).1.ite_div (a := 1 - 1 / 2) (by norm_num))
  rw [← hA] at h1 h2
  set η := (t - s) ^ 2 + |s ^ 2 - t ^ 2|
  have e : η / (2 * (1 / 2) * ((1 - max (s ^ 2) (t ^ 2)) * A)) =
      η / (1 - max (s ^ 2) (t ^ 2)) / A := by
    field_simp
  rw [e] at h2
  have h4 : α * (-C - η / (1 - max (s ^ 2) (t ^ 2)) / A) ≤ α * teacherEnergyValue[ν, f, t, q] :=
    mul_le_mul_of_nonneg_left (by linarith) hα
  have h5 : α * (η / (1 - max (s ^ 2) (t ^ 2)) / A) ≤ (1 - |t|) ^ 2 / (2 * Real.pi) / A := by
    rw [← mul_div_assoc]
    gcongr
  have h6 : (1 - |t|) ^ 2 / (Real.pi * A) = 2 * ((1 - |t|) ^ 2 / (2 * Real.pi) / A) := by
    field_simp
  have h7 : (1 - |t|) ^ 2 / (2 * Real.pi) / A ≤ c + α * C + Real.log 2 := by
    rw [h6] at h1
    linarith
  rw [div_div, div_le_iff₀ (by positivity)] at h7
  linarith

/-- The bounds of `sq_le_mul_one_sub_integral` hold with one constant along overlaps that converge
to `s ∈ (-1, 1)`. -/
private theorem exists_pos_eventually_le_one_sub_integral {tn : ℕ → ℝ} {qn : ℕ → ℝ → ℝ} {c : ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hfs : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (hft : ∀ n, IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, tn n])
    (hs : |s| < 1) (ht : ∀ n, |tn n| < 1) (hlim : Tendsto tn atTop (𝓝 s)) (hα : 0 ≤ α)
    (hq : ∀ n, IsMonotonePath 1 (qn n))
    (hc : ∀ n, conj[tn n] (qn n) ≤ ((c - α * teacherEnergyValue[ν, f, tn n, qn n] : ℝ) : EReal)) :
    ∃ b > 0, ∀ᶠ n in atTop, b ≤ 1 - ∫ u in (0 : ℝ)..1, qn n u := by
  have hs2 := (sq_lt_one_iff_abs_lt_one s).2 hs
  have hs0 : 0 < 1 - |s| := sub_pos.2 hs
  obtain ⟨C, hC⟩ : ∃ C, ∀ r, IsMonotonePath 1 r → -C ≤ teacherEnergyValue[ν, f, s, r] :=
    ⟨_, fun r hr => (abs_le.1 (hfs.abs_integral_monotonePathRecursion_le (hr.max_sub_div hs2))).1⟩
  have h1 : Tendsto (fun n => α * (((tn n - s) ^ 2 + |s ^ 2 - tn n ^ 2|) /
      (1 - max (s ^ 2) (tn n ^ 2)))) atTop (𝓝 (α * (((s - s) ^ 2 + |s ^ 2 - s ^ 2|) /
        (1 - max (s ^ 2) (s ^ 2))))) :=
    (((((hlim.sub_const s).pow 2).add ((hlim.pow 2).const_sub _).abs).div
      ((tendsto_const_nhds.max (hlim.pow 2)).const_sub 1) (by simpa using (sub_pos.2 hs2).ne')
        )).const_mul α
  have h2 : Tendsto (fun n => (1 - |tn n|) ^ 2) atTop (𝓝 ((1 - |s|) ^ 2)) :=
    (hlim.abs.const_sub 1).pow 2
  have h3 : (0 : ℝ) < (1 - |s|) ^ 2 / (2 * Real.pi) := by positivity
  have h4 := h1.eventually_lt (h2.div_const (2 * Real.pi)) (by simpa using h3)
  set K := max (2 * Real.pi * (c + α * C + Real.log 2)) 1
  have hK : 0 < K := one_pos.trans_le (le_max_right _ _)
  refine ⟨(1 - |s|) ^ 2 / 2 / K, by positivity, ?_⟩
  filter_upwards [h4, h2.eventually_const_lt (half_lt_self (by positivity : 0 < (1 - |s|) ^ 2))]
    with n h5 h6
  obtain ⟨h7, h8⟩ := sq_le_mul_one_sub_integral hf hfs (hft n) hs2 (ht n) hα (hq n) hC (hc n) h5.le
  rw [div_le_iff₀ hK]
  have h9 := mul_le_mul_of_nonneg_right (le_max_left (2 * Real.pi * (c + α * C + Real.log 2)) 1)
    (sub_pos.2 h7).le
  linarith

/-- A bound for the compressed paths gives the bound for the path, by the limit `ε → 0`. -/
private theorem le_sub_teacherEnergyValue_of_forall_pathAbove {c : ℝ} {S : EReal}
    (hfs : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s]) (hs : s ^ 2 < 1)
    (hq : IsMonotonePath 1 q) (h : ∀ ε ∈ Ioo (0 : ℝ) 1,
      S ≤ ((c - α * teacherEnergyValue[ν, f, s, pathAbove[q, s, s, ε]] : ℝ) : EReal)) :
    S ≤ ((c - α * teacherEnergyValue[ν, f, s, q] : ℝ) : EReal) := by
  have hps := (hq.max_const (R := max (s ^ 2) (s ^ 2)) ⟨by positivity, by simpa using hs.le⟩).1
  have hε (n : ℕ) : 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hεlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).const_div_atTop _
  have hd := sub_pos.2 hs
  have e (x : ℝ) : max ((max x (max (s ^ 2) (s ^ 2)) - s ^ 2) / (1 - s ^ 2)) 0 =
      max ((x - s ^ 2) / (1 - s ^ 2)) 0 := by
    rw [max_self, ← max_sub_sub_right, sub_self, ← max_div_div_right hd.le]
    simp
  have h1 := hfs.isPathContinuous_integral_monotonePathRecursion
    (q := fun n u => max ((pathAbove[q, s, s, 1 / ((n : ℝ) + 2)] u - s ^ 2) / (1 - s ^ 2)) 0)
    (fun n => (hps.ite_div (sub_pos.2 (hε n).2)).max_sub_div hs) (hq.max_sub_div hs) (by
      filter_upwards [hps.ae_tendsto_ite_div 1] with u hu
      exact ((((hu.comp hεlim).sub_const (s ^ 2)).div_const (1 - s ^ 2)).max
        (tendsto_const_nhds (x := (0 : ℝ)))).trans_eq (by rw [e]))
  exact ge_of_tendsto' ((continuous_coe_real_ereal.tendsto _).comp ((h1.const_mul α).const_sub c))
    fun n => h _ (hε n)

/-- **The limit of values of almost optimal paths.** Let `tn → s ∈ (-1, 1)`, let the paths `qn`
converge on `(0, 1)` to a path `p`, and let the value of `qn n` at the overlap `tn n` be at most
`c`. If the integrals of the paths stay away from `1`, then the value of `p` at the overlap `s` is
at most `c`. -/
private theorem stepPathConjugate_le_sub_of_tendsto {tn : ℕ → ℝ} {qn : ℕ → ℝ → ℝ} {c b : ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hfs : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (hft : ∀ n, IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, tn n])
    (hs : |s| < 1) (ht : ∀ n, |tn n| < 1) (hlim : Tendsto tn atTop (𝓝 s)) (hα : 0 ≤ α)
    (hq : ∀ n, IsMonotonePath 1 (qn n)) (hp : IsMonotonePath 1 q)
    (hqlim : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => qn n u) atTop (𝓝 (q u))) (hb : 0 < b)
    (hbn : ∀ᶠ n in atTop, b ≤ 1 - ∫ u in (0 : ℝ)..1, qn n u)
    (hc : ∀ n, conj[tn n] (qn n) ≤ ((c - α * teacherEnergyValue[ν, f, tn n, qn n] : ℝ) : EReal)) :
    conj[s] q ≤ ((c - α * teacherEnergyValue[ν, f, s, q] : ℝ) : EReal) := by
  have hs2 := (sq_lt_one_iff_abs_lt_one s).2 hs
  have ht2 (n) := (sq_lt_one_iff_abs_lt_one (tn n)).2 (ht n)
  have hR (n) : max (s ^ 2) (tn n ^ 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨(sq_nonneg s).trans (le_max_left _ _), (max_lt hs2 (ht2 n)).le⟩
  have hRlim : Tendsto (fun n => max (s ^ 2) (tn n ^ 2)) atTop (𝓝 (max (s ^ 2) (s ^ 2))) :=
    tendsto_const_nhds.max (hlim.pow 2)
  have hps := (hp.max_const (R := max (s ^ 2) (s ^ 2)) ⟨by positivity, by simpa using hs2.le⟩).1
  have hV := hfs.isPathContinuous_integral_monotonePathRecursion
  -- the bound for the compressed path
  refine le_sub_teacherEnergyValue_of_forall_pathAbove hfs hs2 hp fun ε hε => ?_
  have ha : 0 < 1 - ε := sub_pos.2 hε.2
  have h1 := hV (q := fun n u => max ((pathAbove[qn n, s, tn n, ε] u - s ^ 2) / (1 - s ^ 2)) 0)
    (fun n => (((hq n).max_const (hR n)).1.ite_div ha).max_sub_div hs2)
    ((hps.ite_div ha).max_sub_div hs2) ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => by
      beta_reduce
      split_ifs with h2
      · exact ((((hqlim _ ⟨div_pos hu.1 ha, (div_lt_one ha).2 h2⟩).max hRlim).sub_const
          _).div_const _).max tendsto_const_nhds
      · exact tendsto_const_nhds)
  have h2 : Tendsto (fun n => ((tn n - s) ^ 2 + |s ^ 2 - tn n ^ 2|) /
      (2 * ε * ((1 - max (s ^ 2) (tn n ^ 2)) * b))) atTop (𝓝 0) := by
    have h3 := (((hlim.sub_const s).pow 2).add ((hlim.pow 2).const_sub (s ^ 2)).abs).div
      (((hRlim.const_sub 1).mul_const b).const_mul (2 * ε)) (by
        have := sub_pos.2 hs2
        have := hε.1
        rw [max_self]
        positivity)
    exact h3.trans_eq (by simp)
  refine stepPathConjugate_le_of_ae_tendsto
    (Ln := fun n k ζ h => magnetizationFieldFunctional k ζ h (tn n))
    (fun {k ζ g} _ => ((continuousOn_magnetizationFieldFunctional k ζ g).continuousAt
      (isOpen_Ioo.mem_nhds (abs_lt.1 hs))).tendsto.comp hlim)
    hq ((ae_restrict_mem measurableSet_Ioo).mono hqlim)
    ((continuous_coe_real_ereal.tendsto _).comp
      (((h1.sub h2).const_mul α).const_sub c |>.trans_eq (by rw [sub_zero]))) ?_
  filter_upwards [hbn] with n hn
  refine (hc n).trans (EReal.coe_le_coe_iff.2 (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (le_trans (sub_le_sub_left ?_ _) (teacherEnergyValue_sub_le hf hfs
      (hft n) hs2 (ht2 n) (hq n) (sub_pos.1 (hb.trans_le hn)) hε)) hα) _))
  have h4 : 0 < 1 - max (s ^ 2) (tn n ^ 2) := sub_pos.2 (max_lt hs2 (ht2 n))
  have := hε.1
  gcongr

/-- **The variational value is lower semicontinuous in the overlap** with the teacher at every
`s ∈ (-1, 1)`, along the overlaps at which the activation function satisfies the integrability
conditions. The conditions are assumed at each overlap separately, without uniformity. -/
theorem lowerSemicontinuousWithinAt_teacherParisiValue
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hfs : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (hs : s ∈ Ioo (-1) 1) (hα : 0 ≤ α) :
    LowerSemicontinuousWithinAt (teacherParisiValue ν f α)
      {t | IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, t]} s := by
  have hfin {t : ℝ} (ht : t ∈ Ioo (-1) 1)
      (h : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, t]) :=
    (coe_teacherParisiValue_and_mem_Icc_of_forall_abs_le (α := α) ht fun q hq =>
      h.abs_integral_monotonePathRecursion_le
        (hq.max_sub_div ((sq_lt_one_iff_abs_lt_one t).2 (abs_lt.2 ht)))).1
  refine lowerSemicontinuousWithinAt_iff.2 fun y hy => ?_
  by_contra hcon
  have hmem : ∀ᶠ t in 𝓝[{t | IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, t]}] s,
      IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, t] ∧ t ∈ Ioo (-1 : ℝ) 1 :=
    eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (isOpen_Ioo.eventually_mem hs))
  obtain ⟨tn, hlim, hn⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually hmem)
  replace hlim := hlim.mono_right nhdsWithin_le_nhds
  obtain ⟨c, hyc, hcs⟩ := exists_between hy
  have hsub (n) : ∃ q, IsMonotonePath 1 q ∧
      conj[tn n] q ≤ ((c - α * teacherEnergyValue[ν, f, tn n, q] : ℝ) : EReal) := by
    have h1 : (teacherParisiValue ν f α (tn n) : EReal) < c :=
      EReal.coe_lt_coe_iff.2 ((not_lt.1 (hn n).1).trans_lt hyc)
    rw [hfin (hn n).2.2 (hn n).2.1] at h1
    obtain ⟨q, h1⟩ := iInf_lt_iff.1 h1
    obtain ⟨hq, h2⟩ := iInf_lt_iff.1 h1
    refine ⟨q, hq, ?_⟩
    rw [EReal.coe_sub]
    exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2
      ((add_comm _ _).trans_le h2.le)
  choose qn hq hc using hsub
  have ht (n) : |tn n| < 1 := abs_lt.2 (hn n).2.2
  obtain ⟨b, hb, hbn⟩ := exists_pos_eventually_le_one_sub_integral hf hfs (fun n => (hn n).2.1)
    (abs_lt.2 hs) ht hlim hα hq hc
  obtain ⟨φ, p, hφ, hp, hplim⟩ := exists_subseq_isMonotonePath_tendsto hq
  have h1 := stepPathConjugate_le_sub_of_tendsto hf hfs (fun n => (hn (φ n)).2.1) (abs_lt.2 hs)
    (fun n => ht (φ n)) (hlim.comp hφ.tendsto_atTop) hα (fun n => hq (φ n)) hp hplim hb
    (hφ.tendsto_atTop.eventually hbn) fun n => hc (φ n)
  have h2 : (teacherParisiValue ν f α s : EReal) ≤ c := by
    rw [hfin hs hfs]
    refine (iInf₂_le p hp).trans ((add_le_add_right h1 _).trans_eq ?_)
    rw [← EReal.coe_add, add_sub_cancel]
  exact hcs.not_ge (EReal.coe_le_coe_iff.1 h2)

end Teacher

end SpinGlasses
