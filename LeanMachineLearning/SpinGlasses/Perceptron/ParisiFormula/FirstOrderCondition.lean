/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module


import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathTangent
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.LowerBoundFromTangents
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfWeight
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LipschitzLogSmoothing
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ConvexSmoothing
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentRestriction
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpSecondMoment
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricInstability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StrictConvexityInLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance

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

The proof uses only the tangents of `V` and `ℓ`, see `LowerBoundFromTangents.lean`. For a constant
path `p` it contains the criterion for replica symmetry in the file `ReplicaSymmetryCriterion`.

The second moments are defined with derivatives of the activation. For a convex Lipschitz
activation `f`, which may be piecewise affine, let `S < 1` be larger than all values of `p`. Then
the recursion for `f` with the total variance `1` is the recursion for the smoothing `f_S` of `f`
with the variance `1 - S`, and with the total variance `S`. The function `f_S` has bounded
derivatives, so the condition is stated with `f_S`. The number `S` has no effect. There is no loss
in the assumption that `p` is bounded away from `1`, since all minimizers have this property
(`MinimizerBelowOne.lean`).

## Main results

* `SpinGlasses.le_randomPerceptronParisiValue_of_forall_exists_le`: the condition for a pair of
  paths `p`, `h`.
* `SpinGlasses.randomPerceptronParisiValue_eq_of_forall_exists_le`: a minimizer.
* `SpinGlasses.IsMonotonePath.integral_sub_sum_mul_integral_smoothing_le`: the tangent of the mean
  value for convex Lipschitz activations.
* `SpinGlasses.le_randomPerceptronParisiValue_of_lipschitzWith` and
  `SpinGlasses.randomPerceptronParisiValue_eq_of_lipschitzWith`: the condition and the minimizer for
  convex Lipschitz activations.

## References

* A. Jagannath and I. Tobasco, *Some properties of the phase diagram for mixed p-spin glasses*,
  arXiv:1504.02731, Proposition 1.1 and Corollary 3.7: the condition for mixed `p`-spin models. No
  source was found for the Ising perceptron.
-/

public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {A B : ℝ → ℝ} {a b c₀ v R : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-! ### The condition for a pair of paths -/

/-- The distribution function of the law of the path `q`. -/
local notation "𝔽[" q "]" => fun s =>
  Measure.real (Measure.map q (volume.restrict (Ioo (0 : ℝ) 1))) (Iic s)

/-- The second moments of the derivative for the field functional at the path `h`. -/
local notation "𝔤[" T ", " h "]" =>
  parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) T 𝔽[h]

variable {h p : ℝ → ℝ}

/-- The integrals of the second moments for the field functional do not depend on the total
variance `T`, which is any number that is at least the bound `R` of the field path. -/
theorem IsMonotonePath.integral_fieldSecondMoment_eq (hh : IsMonotonePath R h) {S T t : ℝ}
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
  have hhS : IsMonotonePath S h := hh.mono (by linarith)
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
  have hL (θ : Θ) := (hf θ).lipschitzWith_of_abs_deriv_le (hD θ)
  have hI := IsIntegrableActivation.of_lipschitzWith hm hL h0
  rw [← EReal.coe_le_coe_iff, hI.coe_randomPerceptronParisiValue_eq_iInf_lt_one hα]
  refine le_iInf₂ fun k ζ => le_iInf₂ fun q hq => le_iInf fun hq1 => ?_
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
  · have hL (θ : Θ) := (hf θ).lipschitzWith_of_abs_deriv_le (hD θ)
    exact (IsIntegrableActivation.of_lipschitzWith hm hL
      h0).randomPerceptronParisiValue_le_add_isingEntropy hα hp
  · rw [← EReal.coe_add]
    refine EReal.coe_le_coe_iff.2 (le_of_eq_of_le ?_
      (le_randomPerceptronParisiValue_of_forall_exists_le hm hf hD h0 hf' hD₂ hconv hα hp hh hcond))
    ring

end Family

/-! ### Convex Lipschitz activations -/

/-- The smoothing of the activation `f` with the variance `1 - S`. -/
local notation "𝔰[" f ", " S "]" => fun x : ℝ =>
  Real.log (∫ y, Real.exp (f (x + √(1 - S) * y)) ∂gaussianReal 0 1)

section Lipschitz

variable {K : ℝ≥0} {S : ℝ}

/-- **The size of the smoothing has no effect** on the integrals of the second moments. The path `p`
has values in `[0, S]`, and `S ≤ S' < 1`. -/
theorem IsMonotonePath.integral_secondMoment_smoothing_eq {g : ℝ → ℝ} (hp : IsMonotonePath S p)
    (hg : LipschitzWith K g) (hS : 0 < S) {S' v : ℝ} (hSS : S ≤ S') (hS' : S' < 1)
    (hv : v ∈ Icc 0 S) :
    ∫ s in 0..v, parisiDerivSecondMomentOfWeight 𝔰[g, S'] S' 𝔽[p] s =
      ∫ s in 0..v, parisiDerivSecondMomentOfWeight 𝔰[g, S] S 𝔽[p] s := by
  obtain ⟨D₂, h⟩ := exists_bounds_log_integral_exp_comp_add_of_lipschitzWith K
    (Real.sqrt_pos.2 (sub_pos.2 hS')).ne'
  obtain ⟨h1, h2, h3, h4⟩ := h hg
  have hw := hp.weight_measureReal_Iic S'
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hv.1] at hs
  rw [parisiDerivSecondMomentOfWeight_eq_of_smoothing h1 h2 h3 h4 hS hSS hw.1 hw.2
    (fun r hr => hp.measureReal_Iic_eq_one hr.1) ⟨hs.1, hs.2.trans hv.2⟩]
  simp only [log_integral_exp_log_integral_exp_sqrt_gaussianReal hg.continuous.measurable
    hg.isBigO_one_add_abs hSS hS'.le]

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ}

/-- **The smoothings of a family of convex Lipschitz activations** with the variance `1 - S`,
`S < 1`. They are measurable in the type and the argument, integrable at `0`, and convex. They have
two bounded derivatives, with bounds that do not depend on the type. -/
theorem exists_bounds_smoothing_of_lipschitzWith
    (hm : Measurable (Function.uncurry f)) (hL : ∀ θ, LipschitzWith K (f θ))
    (h0 : Integrable (fun θ => f θ 0) ν) (hconv : ∀ θ, ConvexOn ℝ univ (f θ)) (hS : S < 1) :
    ∃ D₂ : ℝ, Measurable (Function.uncurry fun θ => 𝔰[f θ, S]) ∧
      Integrable (fun θ => 𝔰[f θ, S] 0) ν ∧ ∀ θ, Differentiable ℝ 𝔰[f θ, S] ∧
        (∀ x, |deriv 𝔰[f θ, S] x| ≤ K) ∧ Differentiable ℝ (deriv 𝔰[f θ, S]) ∧
          (∀ x, |deriv (deriv 𝔰[f θ, S]) x| ≤ D₂) ∧ ConvexOn ℝ univ 𝔰[f θ, S] := by
  obtain ⟨D₂, h⟩ := exists_bounds_log_integral_exp_comp_add_of_lipschitzWith K
    (Real.sqrt_pos.2 (sub_pos.2 hS)).ne'
  have hI : IsIntegrableActivation ν fun θ y => f θ (0 + √(1 - S) * y) := by
    refine .of_lipschitzWith (K := K * ‖√(1 - S)‖₊)
      (hm.comp (measurable_fst.prodMk ((measurable_snd.const_mul _).const_add _))) (fun θ => ?_)
      (by simpa using h0)
    refine (hL θ).comp (.of_dist_le_mul fun x y => ?_)
    rw [dist_add_left, Real.dist_eq, ← mul_sub, abs_mul]
    rfl
  refine ⟨D₂, ?_, hI.integrable_log, fun θ => ⟨(h (hL θ)).1, (h (hL θ)).2.1, (h (hL θ)).2.2.1,
    (h (hL θ)).2.2.2, convexOn_log_integral_exp_comp_add_gaussianReal (hL θ) (hconv θ) _⟩⟩
  simpa only [parisiRecursion_one_weight_one] using
    measurable_uncurry_parisiRecursion hm 1 (fun _ => 1) fun _ => √(1 - S)

/-- **The tangent of the mean value for convex Lipschitz activations.** The path `p` and the step
path `q` have values in `[0, S]` with `S < 1`. The second moments are those of the smoothings of the
activations with the variance `1 - S`. -/
theorem IsMonotonePath.integral_sub_sum_mul_integral_smoothing_le
    (hm : Measurable (Function.uncurry f)) (hL : ∀ θ, LipschitzWith K (f θ))
    (h0 : Integrable (fun θ => f θ 0) ν) (hconv : ∀ θ, ConvexOn ℝ univ (f θ))
    (hS : S < 1) (hp : IsMonotonePath S p) (hq : IsStepPath k ζ q) (hqS : q k ≤ S) :
    ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν - (∑ i ∈ Finset.range k, (ζ (i + 1) - ζ i) *
        (∫ θ, (∫ t in 0..q (i + 1), parisiDerivSecondMomentOfWeight 𝔰[f θ, S] S 𝔽[p] t) ∂ν) -
      ∫ θ, (∫ u in (0 : ℝ)..1, ∫ t in 0..p u,
        parisiDerivSecondMomentOfWeight 𝔰[f θ, S] S 𝔽[p] t) ∂ν) / 2 ≤
          ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν := by
  obtain ⟨D₂, hm1, hi1, h⟩ := exists_bounds_smoothing_of_lipschitzWith hm hL h0 hconv hS
  have hO (θ : Θ) := (hL θ).isBigO_one_add_abs
  have hm' (θ : Θ) := (hL θ).continuous.measurable
  simp only [monotonePathRecursion_eq_of_smoothing (hm' _) (hO _) hp hS.le,
    stepPathRecursion_eq_of_smoothing (hm' _) (hO _) hq hqS hS.le]
  exact hp.integral_sub_sum_mul_integral_le hm1 (fun θ => (h θ).1) (fun θ => (h θ).2.1)
    (fun θ => (h θ).2.2.1) (fun θ => (h θ).2.2.2.1) hq hqS hi1 fun θ => (h θ).2.2.2.2

variable {α : ℝ} (hm : Measurable (Function.uncurry f)) (hL : ∀ θ, LipschitzWith K (f θ))
  (h0 : Integrable (fun θ => f θ 0) ν) (hconv : ∀ θ, ConvexOn ℝ univ (f θ)) (hα : 0 ≤ α)
  (hh : IsMonotonePath R h)
  (hcond : ∀ v ∈ Ico (0 : ℝ) 1, ∃ S ∈ Ioo (0 : ℝ) 1, v ≤ S ∧ IsMonotonePath S p ∧
    ∃ T, 0 < T ∧ R ≤ T ∧ ∃ t ∈ Icc 0 T,
    α * (∫ θ, (∫ s in 0..v, parisiDerivSecondMomentOfWeight 𝔰[f θ, S] S 𝔽[p] s) ∂ν -
        ∫ θ, (∫ u in (0 : ℝ)..1, ∫ s in 0..p u,
          parisiDerivSecondMomentOfWeight 𝔰[f θ, S] S 𝔽[p] s) ∂ν) +
      ((∫ s in 0..t, 𝔤[T, h] s) - ∫ u in (0 : ℝ)..1, ∫ s in 0..h u, 𝔤[T, h] s) +
      ∫ u in (0 : ℝ)..1, h u * p u ≤ t * v)
include hm hL h0 hconv hα hh hcond

/-- **The first-order condition for convex Lipschitz activations, lower bound.** The activations
`f θ` are convex with the Lipschitz constant `K`, and need not be differentiable. Let `h` be a field
path with values in `[0, R]`. For `S < 1` that is at least all values of the path `p`, let `J v` be
the mean over the types `θ` of the integrals over `[0, v]` of the second moments at `p` for the
smoothing of `f θ` with the variance `1 - S`. Let `Γ t` be the integral over `[0, t]` of the second
moments for the field functional at `h`. The numbers `S ≥ v` and `T ≥ R` in `J v` and `Γ` are
arbitrary, because they have no effect. If for each `v ∈ [0, 1)` there is `t ≥ 0` with
`α (J v - ∫ J (p u) du) + (Γ t - ∫ Γ (h u) du) + ∫ h p ≤ t v`, then the variational value is at
least `α ∫ V_{f θ}(p) ∂ν + ℓ(h) + ½ ∫ h p`. -/
theorem le_randomPerceptronParisiValue_of_lipschitzWith :
    α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν + monotoneFieldFunctional h +
      (∫ u in (0 : ℝ)..1, h u * p u) / 2 ≤ randomPerceptronParisiValue ν f α := by
  have hI := IsIntegrableActivation.of_lipschitzWith hm hL h0
  rw [← EReal.coe_le_coe_iff, hI.coe_randomPerceptronParisiValue_eq_iInf_lt_one hα]
  refine le_iInf₂ fun k ζ => le_iInf₂ fun q hq => le_iInf fun hq1 => ?_
  have hc (i : ℕ) (hi : i < k) := hcond (q (i + 1))
    ⟨hq.value_nonneg hi, (hq.value_le_last hi).trans_lt hq1⟩
  choose! S hS hvS hpS hT using hc
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk => by
    have h1 := hq.weight_last
    rw [hk, hq.weight_zero] at h1
    exact zero_ne_one h1
  obtain ⟨j, hj, hjS⟩ := (Finset.range k).exists_max_image S ⟨0, Finset.mem_range.2 hk⟩
  rw [Finset.mem_range] at hj
  replace hjS (i : ℕ) (hi : i < k) := hjS i (Finset.mem_range.2 hi)
  have hqS : q k ≤ S j := by
    have := (hvS (k - 1) (by omega)).trans (hjS (k - 1) (by omega))
    rwa [Nat.sub_add_cancel hk] at this
  refine hq.le_add_isingEntropy_of_isMonotonePath hh (A := fun v => α *
    (∫ θ, (∫ s in 0..v, parisiDerivSecondMomentOfWeight 𝔰[f θ, S j] (S j) 𝔽[p] s) ∂ν -
      ∫ θ, (∫ u in (0 : ℝ)..1, ∫ s in 0..p u,
        parisiDerivSecondMomentOfWeight 𝔰[f θ, S j] (S j) 𝔽[p] s) ∂ν)) ?_ fun i hi => ?_
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
      ((hpS j hj).integral_sub_sum_mul_integral_smoothing_le hm hL h0 hconv (hS j hj).2 hq hqS) hα)
    simp only [mul_left_comm _ α, ← Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.sum_weight_sub, one_mul]
    ring
  · obtain ⟨T, hT0, hRT, t, ht, hle⟩ := hT i hi
    refine ⟨T, hT0, hRT, t, ht, le_of_eq_of_le ?_ hle⟩
    have e (θ : Θ) {v : ℝ} (hv : v ∈ Icc 0 (S i)) :=
      (hpS i hi).integral_secondMoment_smoothing_eq (hL θ) (hS i hi).1 (hjS i hi) (hS j hj).2 hv
    congr 3
    · congr 1
      · exact integral_congr_ae (.of_forall fun θ => e θ ⟨hq.value_nonneg hi, hvS i hi⟩)
      · refine integral_congr_ae (.of_forall fun θ => intervalIntegral.integral_congr_ae ?_)
        filter_upwards [Measure.ae_ne volume (1 : ℝ)] with u hu1 hu
        rw [uIoc_of_le zero_le_one] at hu
        exact e θ ((hpS i hi).mem_Icc u ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩)

/-- **The first-order condition for convex Lipschitz activations.** Under the condition of
`SpinGlasses.le_randomPerceptronParisiValue_of_lipschitzWith`, let `h` also be an optimal field path
for `p`: the entropy of `p` is `ℓ(h) + ½ ∫ h p`. Then the path `p` attains the infimum in the
variational formula. -/
theorem randomPerceptronParisiValue_eq_of_lipschitzWith
    (hS : isingEntropy p ≤
      ((monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * p u) / 2 : ℝ) : EReal)) :
    (randomPerceptronParisiValue ν f α : EReal) =
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p := by
  obtain ⟨S, hS1, -, hp, -⟩ := hcond 0 ⟨le_rfl, zero_lt_one⟩
  refine le_antisymm ((IsIntegrableActivation.of_lipschitzWith hm hL
    h0).randomPerceptronParisiValue_le_add_isingEntropy hα (hp.mono hS1.2.le))
    ((add_le_add_right hS _).trans ?_)
  rw [← EReal.coe_add]
  refine EReal.coe_le_coe_iff.2 (le_of_eq_of_le ?_
    (le_randomPerceptronParisiValue_of_lipschitzWith hm hL h0 hconv hα hh hcond))
  ring

end Lipschitz

end SpinGlasses
