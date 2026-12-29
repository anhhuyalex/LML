/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.EMetricSpace.Lipschitz
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.AffineActivation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathMinimizerUniqueness
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StrictConvexityInLaw

/-!
# The minimizer of the perceptron functional is unique for convex activations

Let every pattern of the Ising perceptron have a random type `θ` with the law `ν`, and let `f θ` be
the activation function of this type. The variational value is the infimum of
`α ∫ θ, V_{f θ}(p) ∂ν + S(p)` over the monotone paths `p : (0, 1) → [0, 1]`. This file proves that
the minimizer is unique almost everywhere for every density `α ≥ 0`, if almost every function `f θ`
is convex and Lipschitz with a square integrable Lipschitz constant. The functions need no
derivatives. One activation function is the case of one type.

All minimizers stay below some `v < 1`. If `f θ` is not affine, then `V_{f θ}` is strictly convex in
the law of the path on the paths below `v`, because the last part of the recursion smooths `f θ`. So
the mean over the types is strictly convex, unless almost every `f θ` is affine. In this case, and
also for `α = 0`, the first term of the functional is an affine function of the mean of the path.
Then every minimizer is constant, and two different constant minimizers would give a minimizer with
two values.

## Main results

* `SpinGlasses.IsIntegrableActivation.ae_eq_of_add_isingEntropy_eq_randomPerceptronParisiValue`: two
  minimizers are equal almost everywhere, for random activation functions.
* `SpinGlasses.ae_eq_of_add_isingEntropy_eq_perceptronParisiValue`,
  `SpinGlasses.exists_isMonotonePath_eq_perceptronParisiValue_and_forall_ae_eq`: the case of one
  activation function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SpinGlasses

open scoped PathLaw

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {α : ℝ}

/-- The value of the recursion at the midpoint of two laws is at most the average of the values, for
a convex Lipschitz function. -/
private theorem monotonePathRecursion_le_half_add {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) {T : ℝ} {q p p' : ℝ → ℝ} (hq : IsMonotonePath T q)
    (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p')
    (hlaw : 𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p']) :
    monotonePathRecursion f T q ≤
      1 / 2 * monotonePathRecursion f T p + 1 / 2 * monotonePathRecursion f T p' := by
  have h := monotonePathRecursion_le_sum_of_map_eq hf hconv (s := Finset.univ)
    (c := fun _ : Fin 2 => 1 / 2) (Q := ![p, p']) hq (fun _ _ => by norm_num)
    (fun i _ => by fin_cases i <;> assumption) (by rw [Fin.sum_univ_two]; exact hlaw)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- The minimizer is unique if the functional is the sum of the entropy and of a nonincreasing
affine function of the mean of the path. It is the functional of an affine activation, up to a
constant. The second derivatives in the recursion are zero, so every minimizer is constant. -/
private theorem ae_eq_of_affine_mean {V : (ℝ → ℝ) → ℝ} {A b P : ℝ} (hb : 0 ≤ b)
    (hV : ∀ p, IsMonotonePath 1 p → V p = A - b * ∫ u in (0 : ℝ)..1, p u)
    (hP : ∀ q, IsMonotonePath 1 q → (P : EReal) ≤ (V q : EReal) + isingEntropy q) {p p' : ℝ → ℝ}
    (hp : IsMonotonePath 1 p) (hp' : IsMonotonePath 1 p')
    (h : (V p : EReal) + isingEntropy p ≤ P) (h' : (V p' : EReal) + isingEntropy p' ≤ P) :
    p =ᵐ[volume.restrict (Ioo 0 1)] p' := by
  set g : ℝ → ℝ := fun x => √(2 * b) * x + 0
  have hd (x : ℝ) : HasDerivAt g √(2 * b) x :=
    (((hasDerivAt_id x).const_mul √(2 * b)).add_const 0).congr_deriv (mul_one _)
  have hd' : deriv g = fun _ => √(2 * b) := funext fun x => (hd x).deriv
  have h1 : Differentiable ℝ g := fun x => (hd x).differentiableAt
  have h2 (x : ℝ) : |deriv g x| ≤ |√(2 * b)| := by rw [hd']
  have hL := h1.lipschitzWith_of_abs_deriv_le h2
  have hconv : ConvexOn ℝ univ g :=
    ((LinearMap.mulLeft ℝ √(2 * b)).convexOn convex_univ).add_const 0
  -- the functional `V` and the functional of `g` differ by a constant
  have hVg {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) :
      1 * monotonePathRecursion g 1 q = V q + (b - A) := by
    rw [hV q hq, monotonePathRecursion_affine _ _ hq, Real.sq_sqrt (by positivity)]
    ring
  refine ae_eq_of_forall_ae_eq_const (V := V) (fun q p p' hq hp hp' hlaw => ?_)
    (fun q hq hle => ⟨_, hq.ae_eq_const_of_curvature (α := 1) (L := 0) (D₂ := 0) h1 h2
      (by rw [hd']; exact differentiable_const _) (fun x => by simp [hd'])
      (fun r ζ δ _ _ x => by rw [deriv_deriv_parisiRecursion_affine, abs_zero]) zero_le_one
      (by simp) ?_⟩) hp hp' h h'
  · linarith [monotonePathRecursion_le_half_add hL hconv hq hp hp' hlaw, hVg hq, hVg hp, hVg hp']
  · have hm := hL.continuous.measurable
    have hO := hL.isBigO_one_add_abs
    rw [coe_perceptronParisiValue hm hO zero_le_one, ← iInf_isMonotonePath_eq hm hO]
    refine le_antisymm (le_iInf₂ fun r hr => ?_) (iInf₂_le q hq)
    have e {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) :
        ((1 * monotonePathRecursion g 1 q : ℝ) : EReal) + isingEntropy q =
          V q + isingEntropy q + ((b - A : ℝ) : EReal) := by
      rw [hVg hq, EReal.coe_add, add_right_comm]
    rw [e hq, e hr]
    exact add_le_add_left (hle.trans (hP r hr)) _

namespace IsIntegrableActivation

variable {f : Θ → ℝ → ℝ} {K : Θ → ℝ≥0}

/-- The mean value is Lipschitz in `L¹`, if the Lipschitz constants of the activation functions are
square integrable. -/
theorem abs_integral_monotonePathRecursion_sub_le (h : IsIntegrableActivation ν f) [SFinite ν]
    (hK : Integrable (fun θ => (K θ : ℝ) ^ 2) ν) (hf : ∀ᵐ θ ∂ν, LipschitzWith (K θ) (f θ))
    {q q' : ℝ → ℝ} (hq : IsMonotonePath 1 q) (hq' : IsMonotonePath 1 q') :
    |(∫ θ, monotonePathRecursion (f θ) 1 q' ∂ν) - ∫ θ, monotonePathRecursion (f θ) 1 q ∂ν| ≤
      (∫ θ, (K θ : ℝ) ^ 2 ∂ν) / 2 * ∫ u in (0 : ℝ)..1, |q' u - q u| := by
  rw [← integral_sub (h.integrable_monotonePathRecursion hq')
    (h.integrable_monotonePathRecursion hq), ← integral_div, ← integral_mul_const,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hK.div_const 2).mul_const _) (hf.mono fun θ hθ => ?_)
  exact abs_monotonePathRecursion_sub_le hθ hq hq'

/-- **The mean value is strictly convex in the law of the path,** on the paths with values in
`[0, v]` for `v < 1`, if the activation functions are convex and Lipschitz and it is not true that
almost all of them are affine. -/
theorem integral_monotonePathRecursion_lt_of_map_eq (h : IsIntegrableActivation ν f) [SFinite ν]
    (hf : ∀ᵐ θ ∂ν, LipschitzWith (K θ) (f θ)) (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ))
    (hne : ¬∀ᵐ θ ∂ν, ∃ a c, ∀ x, f θ x = a * x + c) {v : ℝ} (hv : v < 1) {q p p' : ℝ → ℝ}
    (hq : IsMonotonePath v q) (hp : IsMonotonePath v p) (hp' : IsMonotonePath v p')
    (hlaw : 𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'])
    (hpp' : 𝓛[p] ≠ 𝓛[p']) : ∫ θ, monotonePathRecursion (f θ) 1 q ∂ν <
      1 / 2 * (∫ θ, monotonePathRecursion (f θ) 1 p ∂ν) +
        1 / 2 * ∫ θ, monotonePathRecursion (f θ) 1 p' ∂ν := by
  have hi {r : ℝ → ℝ} (hr : IsMonotonePath v r) :=
    h.integrable_monotonePathRecursion (hr.mono hv.le)
  have hi2 := ((hi hp).const_mul (1 / 2)).add ((hi hp').const_mul (1 / 2))
  have hle : ∀ᵐ θ ∂ν, monotonePathRecursion (f θ) 1 q ≤
      1 / 2 * monotonePathRecursion (f θ) 1 p + 1 / 2 * monotonePathRecursion (f θ) 1 p' := by
    filter_upwards [hf, hconv] with θ h1 h2
    exact monotonePathRecursion_le_half_add h1 h2 (hq.mono hv.le) (hp.mono hv.le) (hp'.mono hv.le)
      hlaw
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi hp).const_mul _)
    ((hi hp').const_mul _)]
  refine (integral_mono_ae (hi hq) hi2 hle).lt_of_ne fun heq => hne ?_
  filter_upwards [(integral_eq_iff_of_ae_le (hi hq) hi2 hle).1 heq, hf, hconv] with θ h1 h2 h3
  by_contra hθ
  exact (monotonePathRecursion_lt_of_map_eq_of_convexOn h2 h3 hθ hv one_half_pos one_half_pos hq hp
    hp' hlaw hpp').ne h1

/-- **Two minimizers of the variational problem are equal almost everywhere, for random convex
activation functions.** Let almost every activation function be convex and Lipschitz, and let the
Lipschitz constants be square integrable. Then the minimizer is unique for every density `α ≥ 0`.
There is no condition on derivatives. -/
theorem ae_eq_of_add_isingEntropy_eq_randomPerceptronParisiValue (h : IsIntegrableActivation ν f)
    [SFinite ν] (hK : Integrable (fun θ => (K θ : ℝ) ^ 2) ν)
    (hf : ∀ᵐ θ ∂ν, LipschitzWith (K θ) (f θ)) (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ))
    (hα : 0 ≤ α) {p p' : ℝ → ℝ} (hp : IsMonotonePath 1 p) (hp' : IsMonotonePath 1 p')
    (hpP : ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
      randomPerceptronParisiValue ν f α)
    (hpP' : ((α * ∫ θ, monotonePathRecursion (f θ) 1 p' ∂ν : ℝ) : EReal) + isingEntropy p' =
      randomPerceptronParisiValue ν f α) : p =ᵐ[volume.restrict (Ioo 0 1)] p' := by
  have hP (q : ℝ → ℝ) (hq : IsMonotonePath 1 q) :=
    h.randomPerceptronParisiValue_le_add_isingEntropy hα hq
  set V := fun p => α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν with hV
  rcases hα.eq_or_lt with rfl | hα0
  · exact ae_eq_of_affine_mean (V := V) (A := 0) le_rfl (fun p _ => by simp [hV]) hP hp hp' hpP.le
      hpP'.le
  by_cases hne : ∀ᵐ θ ∂ν, ∃ a c, ∀ x, f θ x = a * x + c
  · -- all activation functions are affine: compare with the constant paths `0` and `1`
    have h0 : IsMonotonePath 1 fun _ => 0 := ⟨monotoneOn_const, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
    have h1 : IsMonotonePath 1 fun _ => 1 := ⟨monotoneOn_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
    have hi := h.integrable_monotonePathRecursion h0
    have hi' : Integrable (fun θ => monotonePathRecursion (f θ) 1 (fun _ => 0) -
        monotonePathRecursion (f θ) 1 fun _ => 1) ν :=
      hi.sub (h.integrable_monotonePathRecursion h1)
    refine ae_eq_of_affine_mean (V := V) (A := V fun _ => 0)
      (b := α * ∫ θ, (monotonePathRecursion (f θ) 1 (fun _ => 0) -
        monotonePathRecursion (f θ) 1 fun _ => 1) ∂ν)
      (mul_nonneg hα (integral_nonneg_of_ae ?_)) (fun q hq => ?_) hP hp hp' hpP.le hpP'.le
    · filter_upwards [hne] with θ ⟨a, c, hac⟩
      rw [show f θ = fun x => a * x + c from funext hac, monotonePathRecursion_affine _ _ h0,
        monotonePathRecursion_affine _ _ h1]
      simp only [Pi.zero_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      nlinarith [sq_nonneg a]
    · simp only [hV]
      rw [mul_assoc, ← mul_sub, ← integral_mul_const, ← integral_sub hi (hi'.mul_const _)]
      refine congrArg _ (integral_congr_ae ?_)
      filter_upwards [hne] with θ ⟨a, c, hac⟩
      rw [show f θ = fun x => a * x + c from funext hac, monotonePathRecursion_affine _ _ h0,
        monotonePathRecursion_affine _ _ h1, monotonePathRecursion_affine _ _ hq]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
  refine ae_eq_of_add_isingEntropy_le_of_forall_lt_one (V := V)
    (C := α * ((∫ θ, (K θ : ℝ) ^ 2 ∂ν) / 2)) (by positivity) (fun q q' hq hq' => ?_)
    (fun v hv q p p' hq hp hp' hlaw hpp' => ?_) hP hp hp' hpP.le hpP'.le
  · simp only [hV, ← mul_sub, abs_mul, abs_of_pos hα0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.abs_integral_monotonePathRecursion_sub_le hK hf hq hq') hα
  · have h1 := mul_lt_mul_of_pos_left (h.integral_monotonePathRecursion_lt_of_map_eq hf hconv hne hv
      hq hp hp' hlaw hpp') hα0
    simp only [hV]
    linarith

end IsIntegrableActivation

/-- **Two minimizers of the variational problem of the Ising perceptron are equal almost
everywhere,** for every convex Lipschitz function `f` and every density `α ≥ 0`. There is no
condition on derivatives. -/
theorem ae_eq_of_add_isingEntropy_eq_perceptronParisiValue {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hconv : ConvexOn ℝ univ f) (hα : 0 ≤ α) {p p' : ℝ → ℝ}
    (hp : IsMonotonePath 1 p) (hp' : IsMonotonePath 1 p')
    (h : ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p =
      perceptronParisiValue f α)
    (h' : ((α * monotonePathRecursion f 1 p' : ℝ) : EReal) + isingEntropy p' =
      perceptronParisiValue f α) : p =ᵐ[volume.restrict (Ioo 0 1)] p' := by
  have hI : IsIntegrableActivation (Measure.dirac ()) fun _ : Unit => f :=
    .of_finite fun _ => ⟨hf.continuous.measurable, hf.isBigO_one_add_abs⟩
  have e : randomPerceptronParisiValue (Measure.dirac ()) (fun _ : Unit => f) α =
      perceptronParisiValue f α := randomPerceptronParisiValue_const _ f α
  refine hI.ae_eq_of_add_isingEntropy_eq_randomPerceptronParisiValue (K := fun _ => K)
    (integrable_const _) (ae_of_all _ fun _ => hf) (ae_of_all _ fun _ => hconv) hα hp hp' ?_ ?_ <;>
  simpa only [integral_const, probReal_univ, one_smul, e]

/-- **The variational problem of the Ising perceptron has exactly one minimizer** for every convex
Lipschitz function `f` and every density `α ≥ 0`. There is no condition on derivatives. -/
theorem exists_isMonotonePath_eq_perceptronParisiValue_and_forall_ae_eq {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hconv : ConvexOn ℝ univ f) (hα : 0 ≤ α) :
    ∃ p, IsMonotonePath 1 p ∧ ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p =
        perceptronParisiValue f α ∧
      ∀ p', IsMonotonePath 1 p' → ((α * monotonePathRecursion f 1 p' : ℝ) : EReal) +
        isingEntropy p' = perceptronParisiValue f α → p' =ᵐ[volume.restrict (Ioo 0 1)] p := by
  obtain ⟨p, hp, h⟩ := exists_isMonotonePath_eq_perceptronParisiValue hf.continuous.measurable
    hf.isBigO_one_add_abs hα
  exact ⟨p, hp, h, fun p' hp' h' =>
    ae_eq_of_add_isingEntropy_eq_perceptronParisiValue hf hconv hα hp' hp h' h⟩

end SpinGlasses
