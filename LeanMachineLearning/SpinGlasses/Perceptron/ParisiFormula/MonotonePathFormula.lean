/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldOverlapPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathContinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TendstoMul

/-!
# The variational formula of the Ising perceptron over monotone paths

The variational value of the Ising perceptron is defined as an infimum over step paths `q` of
`α V(q) + S(q)`, and the entropy `S` is a supremum over step paths `h`. The paper takes the infimum
over all nondecreasing functions `q : (0, 1) → [0, 1]`. This file defines the field functional `ℓ`
for bounded monotone paths and proves that both optimizations have the same value over monotone
paths as over step paths.

## Main declarations

* `SpinGlasses.monotoneFieldFunctional`: the field functional at a monotone path.
* `SpinGlasses.monotoneFieldFunctional_eq_monotonePathRecursion`: it is a value of the recursion.
* `SpinGlasses.abs_monotoneFieldFunctional_sub_le`, `SpinGlasses.monotoneFieldFunctional_concave`:
  it is Lipschitz in `L¹` and concave.
* `SpinGlasses.isingEntropy_eq_iSup_isMonotonePath`: the entropy as a supremum over monotone paths.
* `SpinGlasses.iInf_isMonotonePath_eq`, `SpinGlasses.iInf_isMonotonePath_eq_of_integrable`,
  `SpinGlasses.perceptronParisiValue_eq_iInf_isMonotonePath`:
  the variational value as an infimum over monotone paths.
* `SpinGlasses.perceptronParisiValue_eq_iInf_lt_one`: the infimum over step paths with values less
  than `1`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Definition 2.2, Theorem 2.3,
  Proposition 3.2, Corollary 3.3 and Theorem 3.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

/-- **The field functional at a monotone path** `h`: the infimum of `ℓ` over the step paths that lie
below `h` on `(0, 1)`. -/
noncomputable def monotoneFieldFunctional (h : ℝ → ℝ) : ℝ :=
  ⨅ p : {p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) // IsStepPath p.1 p.2.1 p.2.2 ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, stepPath p.1 p.2.1 p.2.2 u ≤ h u},
      isingFieldFunctional p.val.1 p.val.2.1 p.val.2.2

variable {f : ℝ → ℝ} {T : ℝ} {k : ℕ} {ζ p : ℕ → ℝ} {q h h' : ℝ → ℝ}

theorem monotoneFieldFunctional_def (h : ℝ → ℝ) : monotoneFieldFunctional h =
    ⨅ p : {p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) // IsStepPath p.1 p.2.1 p.2.2 ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, stepPath p.1 p.2.1 p.2.2 u ≤ h u},
        isingFieldFunctional p.val.1 p.val.2.1 p.val.2.2 := rfl

/-! ### The field functional -/

/-- **The field functional at a monotone path is a value of the recursion,** with the function
`log cosh x - T / 2` and any total variance `T` that is a bound of the path. -/
theorem monotoneFieldFunctional_eq_monotonePathRecursion (hT : ∀ u ∈ Ioo (0 : ℝ) 1, h u ≤ T) :
    monotoneFieldFunctional h =
      monotonePathRecursion (fun x => Real.log (Real.cosh x) - T / 2) T h :=
  iInf_congr fun r => isingFieldFunctional_eq_stepPathRecursion r.property.1
    (r.property.1.value_le_of_forall_stepPath_le fun u hu => (r.property.2 u hu).trans (hT u hu))

/-- **Agreement:** at a step path the field functional has the value of the recursion. -/
theorem monotoneFieldFunctional_stepPath (hp : IsStepPath k ζ p) :
    monotoneFieldFunctional (stepPath k ζ p) = isingFieldFunctional k ζ p := by
  have hL := lipschitzWith_log_cosh_sub_const (p k / 2)
  rw [monotoneFieldFunctional_eq_monotonePathRecursion fun u _ => hp.stepPath_le u,
    monotonePathRecursion_stepPath hL.continuous.measurable hL.isBigO_one_add_abs hp le_rfl,
    isingFieldFunctional_def]

/-- **The field functional at a monotone path is the continuous extension** of the values at step
paths. -/
theorem tendsto_isingFieldFunctional_monotoneFieldFunctional (hh : IsMonotonePath T h) {ι : Type*}
    {l : Filter ι} {k : ι → ℕ} {ζ p : ι → ℕ → ℝ} (hp : ∀ i, IsStepPath (k i) (ζ i) (p i))
    (hT : ∀ i, p i (k i) ≤ T)
    (hlim : Tendsto (fun i => ∫ u in (0 : ℝ)..1, |stepPath (k i) (ζ i) (p i) u - h u|) l (𝓝 0)) :
    Tendsto (fun i => isingFieldFunctional (k i) (ζ i) (p i)) l
      (𝓝 (monotoneFieldFunctional h)) := by
  have hL := lipschitzWith_log_cosh_sub_const (T / 2)
  rw [monotoneFieldFunctional_eq_monotonePathRecursion fun u hu => (hh.mem_Icc u hu).2]
  simp only [fun i => isingFieldFunctional_eq_stepPathRecursion (hp i) (hT i)]
  exact tendsto_stepPathRecursion_monotonePathRecursion hL.continuous.measurable
    hL.isBigO_one_add_abs hh hp hT hlim

/-- **The field functional is Lipschitz in `L¹`** with the constant `1 / 2` (Eq. (3.8)), on bounded
monotone paths. -/
theorem abs_monotoneFieldFunctional_sub_le (hh : IsMonotonePath T h) (hh' : IsMonotonePath T h') :
    |monotoneFieldFunctional h' - monotoneFieldFunctional h| ≤
      (∫ u in (0 : ℝ)..1, |h' u - h u|) / 2 := by
  rw [monotoneFieldFunctional_eq_monotonePathRecursion fun u hu => (hh.mem_Icc u hu).2,
    monotoneFieldFunctional_eq_monotonePathRecursion fun u hu => (hh'.mem_Icc u hu).2]
  refine (abs_monotonePathRecursion_sub_le (lipschitzWith_log_cosh_sub_const (T / 2)) hh
    hh').trans_eq ?_
  rw [NNReal.coe_one]
  ring

/-- The field functional does not change if the path changes on a null set. -/
theorem monotoneFieldFunctional_congr_ae (hh : IsMonotonePath T h)
    (hh' : IsMonotonePath T h') (he : h =ᵐ[volume.restrict (Ioo 0 1)] h') :
    monotoneFieldFunctional h = monotoneFieldFunctional h' := by
  have h1 := abs_monotoneFieldFunctional_sub_le hh hh'
  have h2 : ∫ u in (0 : ℝ)..1, |h' u - h u| = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_eq_zero_of_ae (he.mono fun u hu => by simp [hu])
  rw [h2, zero_div] at h1
  exact (sub_eq_zero.1 (abs_nonpos_iff.1 h1)).symm

/-- The field functional at a constant path. -/
theorem isingFieldFunctional_const_eq {r : ℝ} (hr : 0 ≤ r) :
    isingFieldFunctional 1 (fun p => p) (fun p => if p = 0 then 0 else r) =
      monotoneFieldFunctional fun _ => r := by
  rw [← monotoneFieldFunctional_stepPath (isStepPath_const hr)]
  refine monotoneFieldFunctional_congr_ae (T := r) ((isStepPath_const hr).isMonotonePath (by simp))
    (.const ⟨hr, le_rfl⟩) ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
  exact stepPath_const r hu.1.le

/-- The field functional is continuous along bounded monotone paths that converge in `L¹`. -/
theorem tendsto_monotoneFieldFunctional_of_tendsto_integral {h : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hh : ∀ n, IsMonotonePath T (h n)) (hg : IsMonotonePath T g)
    (hlim : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |h n u - g u|) atTop (𝓝 0)) :
    Tendsto (fun n => monotoneFieldFunctional (h n)) atTop (𝓝 (monotoneFieldFunctional g)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => abs_monotoneFieldFunctional_sub_le hg (hh n)) ?_)
  simpa using hlim.div_const 2

/-- **The field functional decreases in the order of the tail integrals,** as in Eq. (3.9). -/
theorem monotoneFieldFunctional_le_of_forall_integral_le (hh : IsMonotonePath T h)
    (hh' : IsMonotonePath T h')
    (hle : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in s..1, h u ≤ ∫ u in s..1, h' u) :
    monotoneFieldFunctional h' ≤ monotoneFieldFunctional h := by
  have hL := lipschitzWith_log_cosh_sub_const (T / 2)
  rw [monotoneFieldFunctional_eq_monotonePathRecursion fun u hu => (hh.mem_Icc u hu).2,
    monotoneFieldFunctional_eq_monotonePathRecursion fun u hu => (hh'.mem_Icc u hu).2]
  have hi := integrable_mul_and_integrable_exp_of_isBigO hL.continuous.measurable
    hL.isBigO_one_add_abs √T
  exact monotonePathRecursion_le_of_forall_integral_le hL.continuous.measurable hi.1 hi.2 hh hh' hle

/-- **The field functional is nonpositive.** -/
theorem monotoneFieldFunctional_nonpos (hh : IsMonotonePath T h) :
    monotoneFieldFunctional h ≤ 0 := by
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := hh.exists_seq_isStepPath
  exact le_of_tendsto' (tendsto_isingFieldFunctional_monotoneFieldFunctional hh
    (fun n => (hr n).1) (fun n => (hr n).2.1) hlr) fun n => isingFieldFunctional_nonpos (hr n).1

/-- A convex combination of two monotone paths is a monotone path. -/
theorem IsMonotonePath.convexCombination (hh : IsMonotonePath T h) (hh' : IsMonotonePath T h')
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : IsMonotonePath T fun u => (1 - a) * h u + a * h' u where
  monotoneOn := fun u hu v hv huv => add_le_add
    (mul_le_mul_of_nonneg_left (hh.monotoneOn hu hv huv) (sub_nonneg.2 ha.2))
    (mul_le_mul_of_nonneg_left (hh'.monotoneOn hu hv huv) ha.1)
  mem_Icc := fun u hu => by
    simpa only [smul_eq_mul] using convex_Icc 0 T (hh.mem_Icc u hu) (hh'.mem_Icc u hu)
      (sub_nonneg.2 ha.2) ha.1 (by ring)

/-- A convex combination of two step paths is a step path as a function on `[0, 1)`. -/
theorem exists_isStepPath_convexCombination {k' : ℕ} {ζ' p' : ℕ → ℝ} (hp : IsStepPath k ζ p)
    (hp' : IsStepPath k' ζ' p') {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ K ξ r, IsStepPath K ξ r ∧ ∀ u ∈ Ico (0 : ℝ) 1,
      stepPath K ξ r u = (1 - a) * stepPath k ζ p u + a * stepPath k' ζ' p' u := by
  obtain ⟨K, ξ, r, r', hr, hr', -, -, he, he'⟩ := exists_common_refinement hp hp'
  refine ⟨K, ξ, _, hr.segment hr' ha, fun u hu => ?_⟩
  rw [← he u hu, ← he' u hu]
  simp only [stepPath_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- If two sequences of monotone paths converge in `L¹(0, 1)`, then their convex combinations
converge too. The combinations are given up to equality on `[0, 1)`. -/
private theorem tendsto_integral_abs_convexCombination_sub (hh : IsMonotonePath T h)
    (hh' : IsMonotonePath T h') {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {r r' g : ℕ → ℝ → ℝ}
    (hr : ∀ n, IsMonotonePath T (r n)) (hr' : ∀ n, IsMonotonePath T (r' n))
    (hg : ∀ n, ∀ u ∈ Ico (0 : ℝ) 1, g n u = (1 - a) * r n u + a * r' n u)
    (hlr : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |r n u - h u|) atTop (𝓝 0))
    (hlr' : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |r' n u - h' u|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, |g n u - ((1 - a) * h u + a * h' u)|) atTop (𝓝 0) := by
  have ha' := sub_nonneg.2 ha.2
  have hb := (hlr.const_mul (1 - a)).add (hlr'.const_mul a)
  rw [mul_zero, mul_zero, add_zero] at hb
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
    abs_nonneg _) (fun n => ?_) hb
  have h1 := ((hr n).intervalIntegrable.sub hh.intervalIntegrable).abs
  have h2 := ((hr' n).intervalIntegrable.sub hh'.intervalIntegrable).abs
  have hgi : IntervalIntegrable (g n) volume 0 1 :=
    ((hr n).convexCombination (hr' n) ha).intervalIntegrable.congr_ae (by
      rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun u hu => (hg n u ⟨hu.1.le, hu.2⟩).symm)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hgi.sub (hh.convexCombination hh' ha).intervalIntegrable).abs
    ((h1.const_mul _).add (h2.const_mul _)) fun u hu => ?_
  calc _ = |(1 - a) * (r n u - h u) + a * (r' n u - h' u)| := by
        rw [hg n u ⟨hu.1.le, hu.2⟩]; exact congrArg _ (by ring)
    _ ≤ _ := (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha', abs_of_nonneg ha.1])

/-- The difference of two monotone paths with values in `[0, T]` is at most `T` in absolute value on
`(0, 1)`. -/
theorem IsMonotonePath.ae_norm_sub_le (hh : IsMonotonePath T h) (hh' : IsMonotonePath T h') :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), ‖h u - h' u‖ ≤ T :=
  (ae_restrict_mem measurableSet_Ioo).mono fun u hu => by
    have h1 := hh.mem_Icc u hu
    have h2 := hh'.mem_Icc u hu
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- The squared difference of two monotone paths with values in `[0, T]` is integrable on
`(0, 1)`. -/
theorem IsMonotonePath.integrable_sub_sq (hh : IsMonotonePath T h) (hh' : IsMonotonePath T h') :
    Integrable (fun u => (h u - h' u) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hd := hh.integrableOn_Ioo.sub hh'.integrableOn_Ioo
  simpa only [sq, Pi.sub_apply] using hd.mul_bdd hd.aestronglyMeasurable (hh.ae_norm_sub_le hh')

/-- If two sequences of monotone paths converge in `L¹(0, 1)`, then the integrals of the squares of
their differences converge. -/
theorem tendsto_integral_sub_sq_of_isMonotonePath {r r' : ℕ → ℝ → ℝ} (hh : IsMonotonePath T h)
    (hh' : IsMonotonePath T h') (hr : ∀ n, IsMonotonePath T (r n))
    (hr' : ∀ n, IsMonotonePath T (r' n))
    (hlr : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |r n u - h u|) atTop (𝓝 0))
    (hlr' : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |r' n u - h' u|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, (r' n u - r n u) ^ 2) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, (h' u - h u) ^ 2)) := by
  have hi {p p' : ℝ → ℝ} (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p') :
      Integrable (fun u => p' u - p u) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hp'.integrableOn_Ioo.sub hp.integrableOn_Ioo
  have hlim : Tendsto (fun n => ∫ u in Ioo (0 : ℝ) 1, ‖(r' n u - r n u) - (h' u - h u)‖) atTop
      (𝓝 0) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      at hlr hlr'
    refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using hlr'.add hlr)
    have h1 := hi hh (hr n)
    have h2 := hi hh' (hr' n)
    rw [← integral_add h2.abs h1.abs]
    refine integral_mono ((hi (hr n) (hr' n)).sub (hi hh hh')).norm (h2.abs.add h1.abs) fun u => ?_
    calc _ = |(r' n u - h' u) - (r n u - h u)| := congrArg _ (by ring)
      _ ≤ _ := abs_sub _ _
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sq]
  exact tendsto_integral_mul_of_tendsto_integral_norm_sub
    (fun n => (hi (hr n) (hr' n)).aestronglyMeasurable) (hi hh hh').aestronglyMeasurable
    (fun n => (hr' n).ae_norm_sub_le (hr n)) (hh'.ae_norm_sub_le hh)
    (fun n => (hi (hr n) (hr' n)).sub (hi hh hh'))
    (fun n => (hi (hr n) (hr' n)).sub (hi hh hh'))
    (by simpa only [sq] using hh'.integrable_sub_sq hh) hlim hlim

/-- **Convergence of the second moments:** if monotone paths `p n` converge in mean to `q`, and
numbers `m n` converge to `c`, then `∫ (p n - m n)²` converges to `∫ (q - c)²`. -/
theorem IsMonotonePath.tendsto_integral_sq_sub {T : ℝ} {q : ℝ → ℝ} (hq : IsMonotonePath T q)
    {p : ℕ → ℝ → ℝ} (hp : ∀ n, IsMonotonePath T (p n)) {m : ℕ → ℝ} {c : ℝ}
    (hmc : Tendsto m atTop (𝓝 c))
    (h : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |p n u - q u|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, (p n u - m n) ^ 2) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, (q u - c) ^ 2)) := by
  have h0 : IsMonotonePath T fun _ => (0 : ℝ) :=
    .const ⟨le_rfl, hq.nonneg_total⟩
  have h1 := tendsto_integral_sub_sq_of_isMonotonePath h0 hq (fun _ => h0) hp (by simp) h
  simp only [sub_zero] at h1
  rw [hq.integral_sq_sub_eq]
  exact ((h1.sub ((hmc.const_mul 2).mul (hq.tendsto_integral hp h))).add (hmc.pow 2)).congr
    fun n => ((hp n).integral_sq_sub_eq _).symm

/-- **Concavity passes from step paths to monotone paths,** with a multiple `c` of the integral of
the squared difference. -/
theorem monotoneFieldFunctional_concave_add_of_isStepPath (hh : IsMonotonePath T h)
    (hh' : IsMonotonePath T h') {a c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (H : ∀ {k k' K : ℕ} {ζ p ζ' p' ξ g : ℕ → ℝ}, IsStepPath k ζ p → IsStepPath k' ζ' p' →
      p k ≤ T → p' k' ≤ T → IsStepPath K ξ g → (∀ u ∈ Ico (0 : ℝ) 1,
        stepPath K ξ g u = (1 - a) * stepPath k ζ p u + a * stepPath k' ζ' p' u) →
      (1 - a) * isingFieldFunctional k ζ p + a * isingFieldFunctional k' ζ' p' +
          c * ∫ u in (0 : ℝ)..1, (stepPath k' ζ' p' u - stepPath k ζ p u) ^ 2 ≤
        isingFieldFunctional K ξ g) :
    (1 - a) * monotoneFieldFunctional h + a * monotoneFieldFunctional h' +
        c * ∫ u in (0 : ℝ)..1, (h' u - h u) ^ 2 ≤
      monotoneFieldFunctional fun u => (1 - a) * h u + a * h' u := by
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := hh.exists_seq_isStepPath
  obtain ⟨ξ', r', -, hr', -, hlr', -⟩ := hh'.exists_seq_isStepPath
  have hrm := fun n => (hr n).1.isMonotonePath (hr n).2.1
  have hrm' := fun n => (hr' n).1.isMonotonePath (hr' n).2.1
  choose K η g hg hgr using fun n =>
    exists_isStepPath_convexCombination (hr n).1 (hr' n).1 ha
  have hgT : ∀ n, g n (K n) ≤ T := fun n => (hg n).value_le_of_forall_stepPath_le fun u hu => by
    rw [hgr n u ⟨hu.1.le, hu.2⟩]
    exact (((hrm n).convexCombination (hrm' n) ha).mem_Icc u hu).2
  exact le_of_tendsto_of_tendsto'
    ((((tendsto_isingFieldFunctional_monotoneFieldFunctional hh (fun n => (hr n).1)
      (fun n => (hr n).2.1) hlr).const_mul (1 - a)).add
      ((tendsto_isingFieldFunctional_monotoneFieldFunctional hh' (fun n => (hr' n).1)
        (fun n => (hr' n).2.1) hlr').const_mul a)).add
      ((tendsto_integral_sub_sq_of_isMonotonePath hh hh' hrm hrm' hlr hlr').const_mul c))
    (tendsto_isingFieldFunctional_monotoneFieldFunctional (hh.convexCombination hh' ha) hg hgT
      (tendsto_integral_abs_convexCombination_sub hh hh' ha hrm hrm' hgr hlr hlr'))
    fun n => H (hr n).1 (hr' n).1 (hr n).2.1 (hr' n).2.1 (hg n) (hgr n)

/-- **The field functional is concave** (Theorem 3.5) on bounded monotone paths. -/
theorem monotoneFieldFunctional_concave (hh : IsMonotonePath T h) (hh' : IsMonotonePath T h')
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (1 - a) * monotoneFieldFunctional h + a * monotoneFieldFunctional h' ≤
      monotoneFieldFunctional fun u => (1 - a) * h u + a * h' u := by
  simpa using monotoneFieldFunctional_concave_add_of_isStepPath hh hh' ha (c := 0)
    fun hp hp' _ _ hg hgr => by simpa using isingFieldFunctional_concave hp hp' hg ha hgr

/-! ### The entropy -/

/-- **The entropy is the supremum over all bounded monotone paths** `h`, for every function `q` that
is integrable and bounded on `(0, 1)`. -/
theorem isingEntropy_eq_iSup_isMonotonePath (hq : IntervalIntegrable q volume 0 1) {C : ℝ}
    (hC : ∀ u ∈ Ioo (0 : ℝ) 1, |q u| ≤ C) : isingEntropy q =
      ⨆ (T : ℝ) (h : ℝ → ℝ) (_ : IsMonotonePath T h),
        ((monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * q u) / 2 : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun k ζ => iSup₂_le fun p hp => ?_)
    (iSup₂_le fun T h => iSup_le fun hh => ?_)
  · refine le_iSup₂_of_le (p k) (stepPath k ζ p) (le_iSup_of_le (hp.isMonotonePath le_rfl) ?_)
    rw [monotoneFieldFunctional_stepPath hp]
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := hh.exists_seq_isStepPath
  have hhq : IntervalIntegrable (fun u => h u * q u) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hq ⊢
    refine hq.bdd_mul (c := T) ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      hh.intervalIntegrable).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
    rw [Real.norm_of_nonneg (hh.mem_Icc u hu).1]
    exact (hh.mem_Icc u hu).2
  have hlim : Tendsto (fun n => ∫ u in (0 : ℝ)..1, stepPath (n + 1) (ξ n) (r n) u * q u) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, h u * q u)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using hlr.const_mul C))
    have hi := (hr n).1.intervalIntegrable_mul hq
    rw [← intervalIntegral.integral_sub hi hhq, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hi.sub hhq).norm
        (((hr n).1.monotone_stepPath.intervalIntegrable.sub hh.intervalIntegrable).abs.const_mul C)
        fun u hu => ?_)
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC u hu) (abs_nonneg _)
  exact le_of_tendsto' ((continuous_coe_real_ereal.tendsto _).comp
    ((tendsto_isingFieldFunctional_monotoneFieldFunctional hh (fun n => (hr n).1)
      (fun n => (hr n).2.1) hlr).add (hlim.div_const 2))) fun n => le_isingEntropy q (hr n).1

/-! ### The variational value -/

/-- **The infimum over monotone paths is the infimum over step paths,** in `[-∞, ∞]`, for every
measurable function `f` such that `f(G)` and `exp f(G)` are integrable, and every `α`. -/
theorem iInf_isMonotonePath_eq_of_integrable (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (α : ℝ) :
    (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q),
      ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q) =
    ⨅ (k : ℕ) (ζ : ℕ → ℝ) (p : ℕ → ℝ) (_ : IsStepPath k ζ p) (_ : p k ≤ 1),
      ((α * stepPathRecursion f 1 k ζ p : ℝ) : EReal) + isingEntropy (stepPath k ζ p) := by
  have hi' : Integrable (fun y => f (√1 * y)) (gaussianReal 0 1) := by simpa using hi
  have he' : Integrable (fun y => Real.exp (f (√1 * y))) (gaussianReal 0 1) := by simpa using he
  exact (((isPathContinuous_monotonePathRecursion_of_integrable hf hi' he').const_mul
    α).iInf_isStepPath_eq_iInf_isMonotonePath isingFieldFunctional fun _ _ _ hp hp1 => by
      rw [monotonePathRecursion_stepPath_of_integrable hf hi' he' hp hp1]).symm

/-- **The infimum over monotone paths is the infimum over step paths** (Theorem 2.3, the right side
of Eq. (2.9)), in `[-∞, ∞]`, for every measurable function of linear growth and every `α`. -/
theorem iInf_isMonotonePath_eq (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|) (α : ℝ) :
    (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q),
      ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q) =
    ⨅ (k : ℕ) (ζ : ℕ → ℝ) (p : ℕ → ℝ) (_ : IsStepPath k ζ p) (_ : p k ≤ 1),
      ((α * stepPathRecursion f 1 k ζ p : ℝ) : EReal) + isingEntropy (stepPath k ζ p) :=
  have h := integrable_and_integrable_exp_of_isBigO hf hO
  iInf_isMonotonePath_eq_of_integrable hf h.1 h.2 α

/-- **The infimum over step paths with the largest value less than `1`** (Corollary 3.3,
Eq. (3.11)), for every measurable function `f` such that `f(G)` and `exp f(G)` are integrable, and
every `α`. -/
theorem iInf_isStepPath_lt_one_eq (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (α : ℝ) :
    (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)) =
    ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  have hi' : Integrable (fun y => f (√1 * y)) (gaussianReal 0 1) := by simpa using hi
  have he' : Integrable (fun y => Real.exp (f (√1 * y))) (gaussianReal 0 1) := by simpa using he
  exact (((isPathContinuous_monotonePathRecursion_of_integrable hf hi' he').const_mul
    α).iInf_isStepPath_lt_one_eq_iInf_isMonotonePath isingFieldFunctional fun _ _ _ hp hp1 => by
      rw [monotonePathRecursion_stepPath_of_integrable hf hi' he' hp hp1]).trans
        (iInf_isMonotonePath_eq_of_integrable hf hi he α)

/-- **The variational value is the infimum over step paths with the largest value less than `1`**
(Corollary 3.3), if `f(G)` and `exp f(G)` are integrable. -/
theorem perceptronParisiValue_eq_iInf_lt_one (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (α : ℝ) :
    perceptronParisiValue f α =
      (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
        ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)).toReal :=
  congrArg EReal.toReal (iInf_isStepPath_lt_one_eq hf hi he α).symm

/-- **The variational value is the infimum over monotone paths** `q : (0, 1) → [0, 1]`, as in
Theorem 2.3, Eq. (2.9), if `f(G)` and `exp f(G)` are integrable, as in Theorem 8.3. -/
theorem perceptronParisiValue_eq_iInf_isMonotonePath (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (α : ℝ) :
    perceptronParisiValue f α =
      (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q),
        ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q).toReal :=
  congrArg EReal.toReal (iInf_isMonotonePath_eq_of_integrable hf hi he α).symm

/-- The variational value is at most the value of the functional at any monotone path. -/
theorem perceptronParisiValue_le_add_isingEntropy {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1))
    {α : ℝ} (hα : 0 ≤ α) {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
    (perceptronParisiValue f α : EReal) ≤
      ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p := by
  rw [coe_perceptronParisiValue_of_integrable hf hi he hα,
    ← iInf_isMonotonePath_eq_of_integrable hf hi he α]
  exact iInf₂_le p hp

/-- Every bounded field path `h` gives a lower bound for the entropy of a bounded path `q`. -/
theorem IsMonotonePath.le_isingEntropy {c : ℝ} (hq : IsMonotonePath c q)
    (hh : IsMonotonePath T h) : ((monotoneFieldFunctional h +
      (∫ u in (0 : ℝ)..1, h u * q u) / 2 : ℝ) : EReal) ≤ isingEntropy q := by
  rw [isingEntropy_eq_iSup_isMonotonePath hq.intervalIntegrable (C := c) fun u hu =>
    (abs_of_nonneg (hq.mem_Icc u hu).1).trans_le (hq.mem_Icc u hu).2]
  exact le_iSup₂_of_le T h (le_iSup_of_le hh le_rfl)

end SpinGlasses
