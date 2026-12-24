/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module


public import LeanMachineLearning.ForMathlib.Order.MonotoneMaximizer
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.InfimumBelowOne
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathTangent
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue

/-!
# A first-order condition for the variational formula of the Ising perceptron

The variational value of the Ising perceptron is the infimum of `α V(q) + S(q)` over the paths `q`
with values in `[0, 1]`, where `S(q)` is the supremum of `ℓ(h) + ½ ∫ h q` over the field paths `h`.
Let `p` be a path and let `h` be a field path. This file gives a condition with one variable
`v ∈ [0, 1)` that implies `α V(q) + S(q) ≥ α V(p) + ℓ(h) + ½ ∫ h p` for all `q`. So `p` is a
minimizer if also `S(p) = ℓ(h) + ½ ∫ h p`. The activation function may be random.

Let `J v` be the integral over `[0, v]` of the second moments of the derivative for `V` at `p`, and
let `Γ t` be the same integral for `ℓ` at `h`. The condition is that for each `v ∈ [0, 1)` there is
`t ≥ 0` with `α (J v - ∫ J (p u) du) + (Γ t - ∫ Γ (h u) du) + ∫ h p ≤ t v`.

The proof uses only the tangents of `V` and `ℓ`, for any functional `V`. The first result is this
abstract statement. For a constant path `p` it contains the criterion for replica symmetry in the
file `ReplicaSymmetryCriterion`.

## Main results

* `SpinGlasses.IsStepPath.exists_fieldPath_forall_mul_le`: a trial field for a path.
* `SpinGlasses.IsStepPath.le_add_isingEntropy_of_tangent`: the lower bound from two tangents.
* `SpinGlasses.le_randomPerceptronParisiValue_of_forall_exists_le`: the condition for a pair of
  paths `p`, `h`.
* `SpinGlasses.randomPerceptronParisiValue_eq_of_forall_exists_le`: a minimizer.
-/

public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {A B : ℝ → ℝ} {a b c₀ v R : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- **A trial field for a path.** Let `B` be continuous on `[0, R]`. If for each value `v` of the
path `q` there is `t ∈ [0, R]` with `A v + B t ≤ t v`, then there is one field path `h` with values
in `[0, R]` and with the partition of `q`, such that `A (q p) + B (h p) ≤ h p * q p` for all `p`. -/
theorem IsStepPath.exists_fieldPath_forall_mul_le (hq : IsStepPath k ζ q)
    (hB : ContinuousOn B (Icc 0 R))
    (h : ∀ p < k, ∃ t ∈ Icc 0 R, A (q (p + 1)) + B t ≤ t * q (p + 1)) :
    ∃ h : ℕ → ℝ, IsStepPath k ζ h ∧ h k ≤ R ∧
      ∀ p < k, A (q (p + 1)) + B (h (p + 1)) ≤ h (p + 1) * q (p + 1) := by
  have hk : 0 < k := by
    by_contra h0
    obtain rfl : k = 0 := by omega
    exact zero_ne_one (hq.weight_zero.symm.trans hq.weight_last)
  obtain ⟨t, ht, -⟩ := h 0 hk
  obtain ⟨H, hH, hmax⟩ := isCompact_Icc.exists_monotone_forall_mul_sub_le ⟨t, ht⟩ hB
  refine ⟨_, hq.comp_monotoneOn (hH.monotoneOn _) (hmax 0).1.1, ?_, fun p hp => ?_⟩
  · simpa only [hk.ne', ite_false] using (hmax _).1.2
  obtain ⟨t, ht, hle⟩ := h p hp
  have := (hmax (q (p + 1))).2 t ht
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  linarith

/-- **The lower bound from two tangents.** Let `v` be a number with the tangent bound
`a - ½ ∫ A (q u) du ≤ v`, and let the field functional have the tangent bound
`b - ½ ∫ B (h u) du ≤ ℓ(h)` for all paths `h` with values in `[0, R]`. If for each value `s` of the
path `q` there is `t ∈ [0, R]` with `A s + B t + c₀ ≤ t s`, then `v + S(q) ≥ a + b + c₀ / 2`. -/
theorem IsStepPath.le_add_isingEntropy_of_tangent (hq : IsStepPath k ζ q)
    (hB : ContinuousOn B (Icc 0 R))
    (hv : a - (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * A (q (p + 1))) / 2 ≤ v)
    (hℓ : ∀ h, IsStepPath k ζ h → h k ≤ R →
      b - (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * B (h (p + 1))) / 2 ≤
        isingFieldFunctional k ζ h)
    (hAB : ∀ p < k, ∃ t ∈ Icc 0 R, A (q (p + 1)) + B t + c₀ ≤ t * q (p + 1)) :
    ((a + b + c₀ / 2 : ℝ) : EReal) ≤ (v : EReal) + isingEntropy (stepPath k ζ q) := by
  obtain ⟨h, hh, hhR, hle⟩ := hq.exists_fieldPath_forall_mul_le (A := fun s => A s + c₀) hB
    fun p hp => by simpa only [add_right_comm] using hAB p hp
  have h3 : ∫ u in (0 : ℝ)..1, stepPath k ζ h u * stepPath k ζ q u =
      ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h (p + 1) * q (p + 1)) := by
    have e := hq.integral_eq_sum (g := fun u => stepPath k ζ h u * stepPath k ζ q u)
      (c := fun p => h (p + 1) * q (p + 1))
      (fun i hi u hu => by rw [hq.stepPath_of_mem_Ico hi hu, hh.stepPath_of_mem_Ico hi hu])
      k.zero_le
    rwa [hq.weight_zero, Nat.Ico_zero_eq_range] at e
  have h4 := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hle p (Finset.mem_range.1 hp))
    (hq.weight_sub_nonneg (Finset.mem_range.1 hp))
  have h5 : ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * c₀ = c₀ := by
    rw [← Finset.sum_mul, hq.sum_weight_sub, one_mul]
  simp only [mul_add, Finset.sum_add_distrib, h5] at h4
  refine le_trans ?_ (add_le_add_right (le_isingEntropy (stepPath k ζ q) hh) _)
  rw [← EReal.coe_add, h3]
  exact EReal.coe_le_coe_iff.2 (by linarith [hℓ h hh hhR])

/-! ### The condition for a pair of paths -/

/-- The distribution function of the law of the path `q`. -/
local notation "𝔽[" q "]" => fun s =>
  Measure.real (Measure.map q (volume.restrict (Ioo (0 : ℝ) 1))) (Iic s)

/-- The second moments of the derivative for the field functional at the path `h`. -/
local notation "𝔤[" T ", " h "]" =>
  parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) T 𝔽[h]

variable {h p : ℝ → ℝ}

/-- The second moments for the field functional do not depend on the total variance. -/
private theorem IsMonotonePath.integral_fieldSecondMoment_eq (hh : IsMonotonePath R h) {S T t : ℝ}
    (hT : 0 < T) (hRT : R ≤ T) (hTS : T ≤ S) (ht : t ∈ Icc 0 T) :
    ∫ s in 0..t, 𝔤[S, h] s = ∫ s in 0..t, 𝔤[T, h] s := by
  have hw := hh.weight_measureReal_Iic S
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  exact parisiDerivSecondMomentOfWeight_log_cosh_eq hT hTS hw.1 hw.2
    (fun r hr => hh.measureReal_Iic_eq_one (hRT.trans hr.1)) ⟨hs.1, hs.2.trans ht.2⟩

/-- The lower bound for one path `q`, from the tangent of the energy functional at some path and the
tangent of the field functional at the path `h`. -/
private theorem IsStepPath.le_add_isingEntropy_of_isMonotonePath (hq : IsStepPath k ζ q)
    (hh : IsMonotonePath R h)
    (hv : a - (∑ i ∈ Finset.range k, (ζ (i + 1) - ζ i) * A (q (i + 1))) / 2 ≤ v)
    (hA : ∀ i < k, ∃ T, 0 < T ∧ R ≤ T ∧ ∃ t ∈ Icc 0 T, A (q (i + 1)) +
      ((∫ s in 0..t, 𝔤[T, h] s) - ∫ u in (0 : ℝ)..1, ∫ s in 0..h u, 𝔤[T, h] s) + c₀ ≤
        t * q (i + 1)) :
    ((a + monotoneFieldFunctional h + c₀ / 2 : ℝ) : EReal) ≤
      (v : EReal) + isingEntropy (stepPath k ζ q) := by
  choose! T hT0 hRT t ht hle using hA
  -- one total variance for all values of the path
  set S := R + 1 + ∑ i ∈ Finset.range k, T i with hSdef
  have hR := hh.nonneg_total
  have hsum : 0 ≤ ∑ i ∈ Finset.range k, T i :=
    Finset.sum_nonneg fun i hi => (hT0 i (Finset.mem_range.1 hi)).le
  have hTS (i : ℕ) (hi : i < k) : T i ≤ S := by
    have := Finset.single_le_sum (f := T) (fun i hi => (hT0 i (Finset.mem_range.1 hi)).le)
      (Finset.mem_range.2 hi)
    linarith
  have hS : 0 < S := by linarith
  have hhS : IsMonotonePath S h :=
    ⟨hh.monotoneOn, fun u hu => ⟨(hh.mem_Icc u hu).1, (hh.mem_Icc u hu).2.trans (by linarith)⟩⟩
  have hw := hhS.weight_measureReal_Iic S
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2 h3 h4
  have hcont := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_parisiDerivSecondMomentOfWeight h1 h2 h3 h4 hw.1 hw.2
      (left_mem_Icc.2 hS.le) (right_mem_Icc.2 hS.le)) left_mem_uIcc
  rw [uIcc_of_le hS.le] at hcont
  refine hq.le_add_isingEntropy_of_tangent (R := S) (B := fun t => (∫ s in 0..t, 𝔤[S, h] s) -
    ∫ u in (0 : ℝ)..1, ∫ s in 0..h u, 𝔤[S, h] s) (hcont.sub continuousOn_const) hv
    (fun g hg hgS => ?_) fun i hi => ⟨t i, ⟨(ht i hi).1, (ht i hi).2.trans (hTS i hi)⟩, ?_⟩
  · refine le_of_eq_of_le ?_ (hhS.sub_sum_mul_integral_le_isingFieldFunctional hg hgS)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hg.sum_weight_sub, one_mul]
  · refine le_of_eq_of_le ?_ (hle i hi)
    rw [hh.integral_fieldSecondMoment_eq (hT0 i hi) (hRT i hi) (hTS i hi) (ht i hi)]
    congr 3
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with u hu1 hu
    rw [uIoc_of_le zero_le_one] at hu
    have := hh.mem_Icc u ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
    exact hh.integral_fieldSecondMoment_eq (hT0 i hi) (hRT i hi) (hTS i hi)
      ⟨this.1, this.2.trans (hRT i hi)⟩

section Family

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ} {D D₂ α : ℝ} (hm : Measurable (Function.uncurry f))
  (hf : ∀ θ, Differentiable ℝ (f θ)) (hD : ∀ θ x, |deriv (f θ) x| ≤ D)
  (h0 : Integrable (fun θ => f θ 0) ν)
include hm hf hD h0

/-- The mean value is a Lipschitz function of the path for the `L¹` distance. -/
private theorem abs_integral_monotonePathRecursion_sub_le {T : ℝ} {p' : ℝ → ℝ}
    (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p') :
    |∫ θ, monotonePathRecursion (f θ) T p' ∂ν - ∫ θ, monotonePathRecursion (f θ) T p ∂ν| ≤
      D.toNNReal ^ 2 / 2 * ∫ u in (0 : ℝ)..1, |p' u - p u| := by
  rw [← integral_sub (hp'.integrable_monotonePathRecursion hm hf hD h0)
    (hp.integrable_monotonePathRecursion hm hf hD h0)]
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := fun θ =>
    monotonePathRecursion (f θ) T p' - monotonePathRecursion (f θ) T p) (ae_of_all _ fun θ =>
      abs_monotonePathRecursion_sub_le ((hf θ).lipschitzWith_of_abs_deriv_le (hD θ)) hp hp')

omit [IsProbabilityMeasure ν] hm h0 in
private theorem integral_stepPathRecursion_eq {T : ℝ} (hq : IsStepPath k ζ q) (hqT : q k ≤ T) :
    ∫ θ, stepPathRecursion (f θ) T k ζ q ∂ν =
      ∫ θ, monotonePathRecursion (f θ) T (stepPath k ζ q) ∂ν := by
  have hL (θ : Θ) := (hf θ).lipschitzWith_of_abs_deriv_le (hD θ)
  simp only [monotonePathRecursion_stepPath (hL _).continuous.measurable
    (hL _).isBigO_one_add_abs hq hqT]

/-- The variational value is finite: it is the infimum in `[-∞, ∞]`. -/
private theorem coe_randomPerceptronParisiValue_eq (hα : 0 ≤ α) :
    (randomPerceptronParisiValue ν f α : EReal) =
      ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
        ((α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν : ℝ) : EReal) +
          isingEntropy (stepPath k ζ q) := by
  obtain ⟨B, hB⟩ := exists_forall_abs_monotonePathRecursion_le D.toNNReal 1
  refine coe_isingParisiValue (c := α * -∫ θ, (|f θ 0| + B) ∂ν) fun k ζ q hq hq1 => ?_
  rw [integral_stepPathRecursion_eq hf hD hq hq1]
  refine mul_le_mul_of_nonneg_left ?_ hα
  refine (abs_le.1 ((abs_integral_le_integral_abs).trans (integral_mono
    ((hq.isMonotonePath hq1).integrable_monotonePathRecursion hm hf hD h0).abs
      (h0.abs.add (integrable_const B)) fun θ => ?_))).1
  exact hB ((hf θ).lipschitzWith_of_abs_deriv_le (hD θ)) (hq.isMonotonePath hq1)

variable (hf' : ∀ θ, Differentiable ℝ (deriv (f θ))) (hD₂ : ∀ θ x, |deriv (deriv (f θ)) x| ≤ D₂)
  (hconv : ∀ θ, ConvexOn ℝ univ (f θ)) (hα : 0 ≤ α) (hp : IsMonotonePath 1 p)
  (hh : IsMonotonePath R h)
  (hcond : ∀ v ∈ Ico (0 : ℝ) 1, ∃ T, 0 < T ∧ R ≤ T ∧ ∃ t ∈ Icc 0 T,
    α * (∫ θ, (∫ s in 0..v, parisiDerivSecondMomentOfWeight (f θ) 1 𝔽[p] s) ∂ν -
        ∫ θ, (∫ u in (0 : ℝ)..1, ∫ s in 0..p u,
          parisiDerivSecondMomentOfWeight (f θ) 1 𝔽[p] s) ∂ν) +
      ((∫ s in 0..t, 𝔤[T, h] s) - ∫ u in (0 : ℝ)..1, ∫ s in 0..h u, 𝔤[T, h] s) +
      ∫ u in (0 : ℝ)..1, h u * p u ≤ t * v)
include hf' hD₂ hconv hα hp hh hcond

/-- **The first-order condition for the Ising perceptron, lower bound.** Let `p` be a path with
values in `[0, 1]` and let `h` be a field path with values in `[0, R]`. Let `J v` be the mean over
the types `θ` of the integrals over `[0, v]` of the second moments for `f θ` at the path `p`, and
let `Γ t` be the integral over `[0, t]` of the second moments for the field functional at `h`. The
total variance `T ≥ R` in `Γ` is arbitrary, because it has no effect on `Γ`. If for each
`v ∈ [0, 1)` there is `t ≥ 0` with
`α (J v - ∫ J (p u) du) + (Γ t - ∫ Γ (h u) du) + ∫ h p ≤ t v`, then the variational value is at
least `α ∫ V_{f θ}(p) ∂ν + ℓ(h) + ½ ∫ h p`. -/
theorem le_randomPerceptronParisiValue_of_forall_exists_le :
    α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν + monotoneFieldFunctional h +
      (∫ u in (0 : ℝ)..1, h u * p u) / 2 ≤ randomPerceptronParisiValue ν f α := by
  rw [← EReal.coe_le_coe_iff, coe_randomPerceptronParisiValue_eq hm hf hD h0 hα,
    ← iInf_isStepPath_lt_one_eq_of_tendsto fun k ζ q hq hq1 => ?_]
  · refine le_iInf₂ fun k ζ => le_iInf₂ fun q hq => le_iInf fun hq1 => ?_
    refine hq.le_add_isingEntropy_of_isMonotonePath hh (A := fun v => α *
      (∫ θ, (∫ s in 0..v, parisiDerivSecondMomentOfWeight (f θ) 1 𝔽[p] s) ∂ν -
        ∫ θ, (∫ u in (0 : ℝ)..1, ∫ s in 0..p u,
          parisiDerivSecondMomentOfWeight (f θ) 1 𝔽[p] s) ∂ν)) ?_ fun i hi =>
      hcond _ ⟨hq.value_nonneg hi, (hq.value_le_last hi).trans_lt hq1⟩
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
      (hp.integral_sub_sum_mul_integral_le hm hf hD hf' hD₂ hq hq1.le h0 hconv) hα)
    simp only [mul_left_comm _ α, ← Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.sum_weight_sub, one_mul]
    ring
  · refine Tendsto.const_mul α (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) (g := fun c : ℝ => D.toNNReal ^ 2 / 2 *
        (|c - 1| * ∫ u in (0 : ℝ)..1, |stepPath k ζ q u|)) ?_
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))))
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with c hc
    have hcq := hq.const_mul hc.1.le
    have hc1 : c * q k ≤ 1 := (mul_le_of_le_one_left (hq.value_nonneg le_rfl) hc.2.le).trans hq1
    rw [integral_stepPathRecursion_eq hf hD hq hq1,
      integral_stepPathRecursion_eq hf hD hcq hc1]
    have e (u : ℝ) : |stepPath k ζ (fun p => c * q p) u - stepPath k ζ q u| =
        |c - 1| * |stepPath k ζ q u| := by rw [stepPath_const_mul, ← sub_one_mul, abs_mul]
    have h := abs_integral_monotonePathRecursion_sub_le hm hf hD h0 (hq.isMonotonePath hq1)
      (hcq.isMonotonePath hc1)
    simp only [e, intervalIntegral.integral_const_mul] at h
    exact h

/-- **The first-order condition for the Ising perceptron.** Under the condition of
`SpinGlasses.le_randomPerceptronParisiValue_of_forall_exists_le`, let `h` also be an optimal field
path for `p`: the entropy of `p` is `ℓ(h) + ½ ∫ h p`. Then the path `p` attains the infimum in the
variational formula. -/
theorem randomPerceptronParisiValue_eq_of_forall_exists_le
    (hS : isingEntropy p ≤
      ((monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * p u) / 2 : ℝ) : EReal)) :
    (randomPerceptronParisiValue ν f α : EReal) =
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p := by
  refine le_antisymm ?_ ((add_le_add_right hS _).trans ?_)
  · rw [coe_randomPerceptronParisiValue_eq hm hf hD h0 hα, ← iInf_isMonotonePath_eq_of_tendsto
      (W := fun q => α * ∫ θ, monotonePathRecursion (f θ) 1 q ∂ν)
      (fun k ζ q hq hq1 => by rw [integral_stepPathRecursion_eq hf hD hq hq1])
      fun q hq k ζ r hr hr1 hlim => ?_]
    · exact iInf₂_le p hp
    refine Tendsto.const_mul α (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
      (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using hlim.const_mul ((D.toNNReal : ℝ) ^ 2 / 2))))
    rw [integral_stepPathRecursion_eq hf hD (hr n) (hr1 n)]
    exact abs_integral_monotonePathRecursion_sub_le hm hf hD h0 hq ((hr n).isMonotonePath (hr1 n))
  · rw [← EReal.coe_add]
    refine EReal.coe_le_coe_iff.2 (le_of_eq_of_le ?_
      (le_randomPerceptronParisiValue_of_forall_exists_le hm hf hD h0 hf' hD₂ hconv hα hp hh hcond))
    ring

end Family

end SpinGlasses
