/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOverlapLimit
public import Mathlib.Topology.GDelta.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.CorrelationSemicontinuity

/-!
# Unbounded activation functions near one overlap with the teacher

The Parisi formula with a teacher for an unbounded activation function `f` needs that bounded
functions approximate `f` at all overlaps `s` with the teacher at the same time
(`IsTeacherActivation`). In this file `f` and `exp f` only have to be integrable at every single
overlap, after an integrable function of the type and the field of the teacher is subtracted.

* By Baire's theorem the approximation is then uniform near most overlaps: for all `s` in a residual
  set of `(-1, 1)` the condition holds along the filter `𝓝 s`.
* At such an overlap `s` the free energy per spin of the configurations with an overlap near `s`
  converges to `log 2 + teacherParisiValue ν f α s`, as for bounded functions.
* So the variational value at most overlaps is a lower bound for the limit of the free energy.

The statement at one overlap can fail for the other overlaps. An example for `s = 0` is
`f θ z y = -∑ₙ 1{n ^ 2 ≤ z ≤ n ^ 2 + 1, |y - z / n| ≤ 4 √n} / pₙ`, where the sum is over `n ≥ n₀`
and `pₙ` is the probability of `n ^ 2 ≤ z ≤ n ^ 2 + 1`. It satisfies the integrability conditions at
every overlap. But for odd `N` the configurations with an overlap in `[0, 2 / N]` have the overlap
`1 / N`, and with a high probability all of them have the energy `-1 / p_N` for a pattern with
`N ^ 2 ≤ z ≤ N ^ 2 + 1`. This costs a positive free energy per spin.

## Main results

* `SpinGlasses.eventually_residual_isTeacherActivation_nhds`: the condition near most overlaps.
* `SpinGlasses.IsTeacherActivation.tendsto_integral_log_sum_exp_overlap_mem_Icc`: the limit of the
  free energy at an overlap near which `f` satisfies the condition.
* `SpinGlasses.IsTeacherActivation.eventually_le_integral_freeEnergy`: the lower bound.

## References

* No source is known for these statements. The formula for unbounded activation functions without a
  teacher is in OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped ENNReal Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ → ℝ} {α s : ℝ}

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
local notation "atOverlap[" f ", " s "]" => fun (θ : Θ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-- The law of the type, the field of the teacher and an independent standard Gaussian variable. -/
local notation "teacherLaw[" ν "]" =>
  Measure.prod (Measure.prod ν (gaussianReal 0 1)) (gaussianReal 0 1)

/-! ### Approximation near most overlaps -/

omit [IsProbabilityMeasure ν] in
/-- Errors `e n ≥ 0` which tend to `0` in mean at every overlap are small near most overlaps, at the
same time for all overlaps in a neighbourhood. -/
private theorem eventually_residual_forall_exists_eventually_integral_le
    {e : ℕ → (Θ × ℝ) × ℝ → ℝ} (hm : ∀ n, Measurable (e n)) (h0 : ∀ n x, 0 ≤ e n x)
    (hi : ∀ n, ∀ s ∈ Ioo (-1 : ℝ) 1,
      Integrable (fun z => e n (z.1, s * z.1.2 + √(1 - s ^ 2) * z.2)) teacherLaw[ν])
    (hlim : ∀ s ∈ Ioo (-1 : ℝ) 1, Tendsto (fun n =>
      ∫ z, e n (z.1, s * z.1.2 + √(1 - s ^ 2) * z.2) ∂teacherLaw[ν]) atTop (𝓝 0)) :
    ∀ᶠ s : Ioo (-1 : ℝ) 1 in residual _, ∀ δ > 0, ∃ n, ∀ᶠ r in 𝓝 (s : ℝ),
      ∫ z, e n (z.1, r * z.1.2 + √(1 - r ^ 2) * z.2) ∂teacherLaw[ν] ≤ δ := by
  have key := eventually_residual_tendsto_lintegral_correlated_gaussian (ν := ν)
    (h := fun n x => ENNReal.ofReal (e n x)) (fun n => (hm n).ennreal_ofReal) fun s hs => by
      simp only [← ofReal_integral_eq_lintegral_ofReal (hi _ s hs) (ae_of_all _ fun _ => h0 _ _)]
      simpa using ENNReal.tendsto_ofReal (hlim s hs)
  filter_upwards [key] with s hs δ hδ
  obtain ⟨n, hn⟩ := (hs.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ))).curry.exists
  refine ⟨n, ?_⟩
  rw [← map_nhds_subtypeVal_eq_nhds s.property (isOpen_Ioo.mem_nhds s.property), eventually_map]
  filter_upwards [hn] with r hr
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n r r.property) (ae_of_all _ fun _ => h0 _ _)] at hr
  exact (ENNReal.ofReal_le_ofReal_iff hδ.le).1 hr

/-- **Integrability at every overlap gives the approximation near most overlaps.** Let `a θ z` be
integrable, and let `h = f - a`. Suppose that `h` and `exp h` are integrable at every overlap
`s ∈ (-1, 1)`. Then for all `s` in a residual set of `(-1, 1)` the function `f` is an activation
function near `s`: for every `δ > 0` one bounded function approximates `f` with an error of at most
`δ` at all overlaps in a neighbourhood of `s`. -/
theorem eventually_residual_isTeacherActivation_nhds
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {a : Θ × ℝ → ℝ} (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) {h : Θ → ℝ → ℝ → ℝ}
    (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hi : ∀ s ∈ Ioo (-1 : ℝ) 1, Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (he : ∀ s ∈ Ioo (-1 : ℝ) 1,
      Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν]) :
    ∀ᶠ s : Ioo (-1 : ℝ) 1 in residual _, IsTeacherActivation ν f (𝓝 (s : ℝ)) := by
  have hhm : Measurable fun x : (Θ × ℝ) × ℝ => h x.1.1 x.1.2 x.2 := by
    simp only [hh]
    fun_prop
  have h1 := eventually_residual_forall_exists_eventually_integral_le (ν := ν)
    (e := fun n x => max (-(n : ℝ) - h x.1.1 x.1.2 x.2) 0)
    (fun n => (measurable_const.sub hhm).max measurable_const)
    (fun _ _ => le_max_right _ _)
    (fun n s hs => ((integrable_const _).sub (hi s hs)).sup (integrable_const 0))
    fun s hs => (tendsto_integral_max_neg_sub_atTop (hi s hs)).comp tendsto_natCast_atTop_atTop
  have h2 := eventually_residual_forall_exists_eventually_integral_le (ν := ν)
    (e := fun n x => Real.exp (h x.1.1 x.1.2 x.2) - Real.exp (min (h x.1.1 x.1.2 x.2) n))
    (fun n => hhm.exp.sub (hhm.min measurable_const).exp)
    (fun _ _ => sub_nonneg.2 (Real.exp_le_exp.2 (min_le_left _ _)))
    (fun n s hs => (he s hs).sub (integrable_exp_min (hi s hs).1.aemeasurable (he s hs) n))
    fun s hs => (tendsto_integral_exp_sub_exp_min_atTop (hi s hs).1.aemeasurable
      (he s hs)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1, h2] with s h1 h2
  have hs := isOpen_Ioo.mem_nhds s.property
  exact .of_uniform_truncation hf hm ha hh (mem_of_superset hs hi) (mem_of_superset hs he)
    (fun δ hδ => (h1 δ hδ).imp' (fun n : ℕ => (n : ℝ)) fun _ h => h)
    fun δ hδ => (h2 δ hδ).imp' (fun n : ℕ => (n : ℝ)) fun _ h => h

/-! ### The limit at one overlap -/

/-- **The limit of the free energy at one overlap for unbounded activation functions.** Let `f`
satisfy the conditions of `IsTeacherActivation` near `s ∈ (-1, 1)`, and let `M N / N → α > 0`. Let
the intervals `[a N, b N]` shrink to `s` and contain `[s, s + 2 / N]`. Then the mean free energy per
spin of the configurations with an overlap in `[a N, b N]` converges to
`log 2 + teacherParisiValue ν f α s`, for all teachers `τ N`. -/
theorem IsTeacherActivation.tendsto_integral_log_sum_exp_overlap_mem_Icc
    (hf : IsTeacherActivation ν f (𝓝 s)) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hs : s ∈ Ioo (-1) 1) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 s)) (hb : Tendsto b atTop (𝓝 s)) (has : ∀ᶠ N in atTop, a N ≤ s)
    (hsb : ∀ᶠ N : ℕ in atTop, s + 2 / N ≤ b N) (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log (∑ σ : overlapSlice[N, τ N, a N, b N],
      Real.exp (∑ i, teacherEnergy[N, f, τ N] σ.val (x i)))
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
          (𝓝 (Real.log 2 + teacherParisiValue ν f α s)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hα1 : 0 < α + 1 := by positivity
  set δ := ε / (4 * (α + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : (α + 1) * δ = ε / 4 := by rw [hδ]; field_simp
  obtain ⟨g, φ, C, -, hg, hC, hφ, hr⟩ := hf.exists_replacement δ hδ0
  have hgi : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[g, s] :=
    .of_abs_le (measurable_uncurry_overlap hg s) fun _ _ => hC _ _ _
  have hP := abs_teacherParisiValue_sub_le hf.eventually_isIntegrableActivation.self_of_nhds hgi
    hr.self_of_nhds.1 hr.self_of_nhds.2 hs hα.le
  have hlim := SpinGlasses.tendsto_integral_log_sum_exp_overlap_mem_Icc (ν := ν) hg hC hα hM hs ha
    hb has hsb τ
  filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 4) (by positivity), eventually_ne_atTop 0,
    hM.eventually_le_const (lt_add_one α), (ha.Icc hb).eventually (eventually_smallSets.2
      ⟨_, hr, fun t ht => ht⟩)] with N h1 hN0 hMN hI
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  obtain ⟨h2, h3⟩ := integrable_and_integral_abs_log_sum_exp_mem_teacher_sub_le hf.measurable hg hφ
    (U := {r | IsActivationReplacement (ν.prod (gaussianReal 0 1)) atOverlap[f, r] atOverlap[g, r]
      atOverlap[φ, r] ∧ ∫ z, uncurry atOverlap[φ, r] z ∂teacherLaw[ν] ≤ δ}) hr.self_of_nhds hs
    (fun r hr => hr) hN0 (τ N) (M N) (I := Icc (a N) (b N)) fun σ hσ => hI hσ
  have hG := integrable_log_sum_exp fun σ : overlapSlice[N, τ N, a N, b N] =>
    integrable_sum_teacherEnergy (ν := ν) hg hC (M N) (τ N) σ.val
  have h4 : |(∫ x, Real.log (∑ σ : overlapSlice[N, τ N, a N, b N],
      Real.exp (∑ i, teacherEnergy[N, g, τ N] σ.val (x i)))
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) -
      ∫ x, Real.log (∑ σ : overlapSlice[N, τ N, a N, b N],
        Real.exp (∑ i, teacherEnergy[N, f, τ N] σ.val (x i)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])| ≤ M N * δ := by
    rw [← integral_sub hG ((hG.sub h2).congr (.of_forall fun _ => sub_sub_cancel _ _))]
    exact abs_integral_le_integral_abs.trans h3
  have h5 : (N : ℝ)⁻¹ * (M N * δ) ≤ ε / 4 := by
    rw [← hδε, ← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right hMN hδ0.le
  have h6 := (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hN.le)).trans h5
  rw [← abs_of_pos (inv_pos.2 hN), ← abs_mul, abs_of_pos (inv_pos.2 hN), mul_sub] at h6
  have h7 : α * δ ≤ ε / 4 := by rw [← hδε]; gcongr; linarith
  rw [Real.dist_eq] at h1 ⊢
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h6 hP
  constructor <;> linarith [h1.1, h1.2, h6.1, h6.2, hP.1, hP.2]

/-! ### The lower bound for the free energy -/

/-- The energy of a configuration is integrable, if `f` is integrable at its overlap with the
teacher. -/
theorem integrable_sum_teacherEnergy_of_integrable
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ σ : Fin N → ℤˣ)
    (h : Integrable (uncurry atOverlap[f, overlap[N, τ, σ]]) teacherLaw[ν]) :
    Integrable (fun x : Fin M → Θ × (Fin N → ℝ) => ∑ i, teacherEnergy[N, f, τ] σ (x i))
      (Measure.pi fun _ => typedPatternLaw[ν, N]) := by
  obtain ⟨T, hT, hTr⟩ := exists_measurePreserving_teacherEnergy_resampled ν hN τ M
  have hm : Measurable fun x : Fin M → Θ × (Fin N → ℝ) => ∑ i, teacherEnergy[N, f, τ] σ (x i) :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_teacherEnergy hf τ σ).comp (measurable_pi_apply i)
  refine (hT.integrable_comp hm.aestronglyMeasurable).1 ?_
  simp only [comp_def, hTr]
  have h1 := (identDistrib_resampledEnergy (ν := ν) hf hN τ σ).integrable_iff.2 h
  refine integrable_finsetSum _ fun i _ => ?_
  have h2 := integrable_comp_eval
    (μ := fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) (i := i) h1
  exact h2

/-- **The variational value at one overlap is a lower bound for the free energy.** Let `f` satisfy
the conditions of `IsTeacherActivation` near `s ∈ (-1, 1)`, and let `f` be integrable at every
overlap in `[-1, 1]`. If `M N / N → α > 0`, then for every `ε > 0` the mean free energy per spin is
eventually at least `teacherParisiValue ν f α s - ε`, for all teachers `τ N`. -/
theorem IsTeacherActivation.eventually_le_integral_freeEnergy
    (hf : IsTeacherActivation ν f (𝓝 s))
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν]) (hα : 0 < α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hs : s ∈ Ioo (-1) 1)
    (τ : ∀ N, Fin N → ℤˣ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, teacherParisiValue ν f α s - ε ≤
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy teacherEnergy[N, f, τ N] x
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) := by
  have hb : Tendsto (fun N : ℕ => s + 2 / (N : ℝ)) atTop (𝓝 s) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add s
  have h := hf.tendsto_integral_log_sum_exp_overlap_mem_Icc hα hM hs (a := fun _ => s)
    tendsto_const_nhds hb (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_rfl) τ
  filter_upwards [h.eventually (lt_mem_nhds (sub_lt_self _ hε)), eventually_ne_atTop 0]
    with N h1 hN0
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  have hE (σ : Fin N → ℤˣ) := integrable_sum_teacherEnergy_of_integrable (ν := ν) hf.measurable hN0
    (M N) (τ N) σ (hi _ (abs_le.1 (abs_inv_mul_units_dotProduct_le_one (c := (N : ℝ)) (by simp)
      (τ N) σ)))
  obtain ⟨σ, hσ⟩ := exists_overlap_mem_Icc hN0 (τ N) (Ioo_subset_Icc_self hs)
  have : Nonempty overlapSlice[N, τ N, s, s + 2 / N] := ⟨⟨σ, hσ⟩⟩
  have h2 := integral_log_sum_exp_le_add_of_injective (k := N * Real.log 2)
    (E := fun (x : Fin (M N) → Θ × (Fin N → ℝ)) (σ : overlapSlice[N, τ N, s, s + 2 / N]) =>
      ∑ i, teacherEnergy[N, f, τ N] σ.val (x i))
    (H := fun (x : Fin (M N) → Θ × (Fin N → ℝ)) (σ : Fin N → ℤˣ) =>
      -Real.log (2 ^ N) + ∑ i, teacherEnergy[N, f, τ N] σ (x i)) (fun σ => hE σ.val)
    (fun σ => (integrable_const _).add (hE σ)) Subtype.val_injective fun x σ => by
      rw [Real.log_pow]
      linarith
  simp only [← isingPatternFreeEnergy_eq_log_sum_exp teacherEnergy[N, f, τ N]] at h2
  have h3 := h1.trans_le (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hN.le))
  rw [mul_add, inv_mul_cancel_left₀ hN.ne'] at h3
  linarith

/-- **Lower bound for activation functions that are integrable at every overlap.** Let `a θ z` be
integrable, and let `h = f - a`. Suppose that `h` and `exp h` are integrable at every overlap
`s ∈ [-1, 1]`; no uniformity in `s` is assumed. Then for all `s` in a residual set of `(-1, 1)` the
value `teacherParisiValue ν f α s` is a lower bound for the limit inferior of the mean free energy
per spin. -/
theorem eventually_residual_eventually_le_integral_freeEnergy
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {a : Θ × ℝ → ℝ} (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) {h : Θ → ℝ → ℝ → ℝ}
    (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (he : ∀ s ∈ Icc (-1 : ℝ) 1,
      Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν]) (hα : 0 < α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (τ : ∀ N, Fin N → ℤˣ) :
    ∀ᶠ s : Ioo (-1 : ℝ) 1 in residual _, ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      teacherParisiValue ν f α s - ε ≤
        (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy teacherEnergy[N, f, τ N] x
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) := by
  filter_upwards [eventually_residual_isTeacherActivation_nhds hf hm ha hh
    (fun s hs => hi s (Ioo_subset_Icc_self hs)) fun s hs => he s (Ioo_subset_Icc_self hs)]
      with s hs ε hε
  refine hs.eventually_le_integral_freeEnergy (fun s hs => ?_) hα hM s.property τ hε
  exact ((hi s hs).add (ha.comp_fst _)).congr (.of_forall fun z => by simp [uncurry, hh])

end SpinGlasses
