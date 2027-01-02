/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.EMetricSpace.Lipschitz
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalPerturbation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrictConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StrictConvexityInLaw

/-!
# The minimizer of the perceptron functional is unique for convex activations

Let every pattern of the Ising perceptron have a random type `θ` with the law `ν`, and let `f θ` be
the activation function of this type. The variational value is the infimum of
`α ∫ θ, V_{f θ}(p) ∂ν + S(p)` over the monotone paths `p : (0, 1) → [0, 1]`. This file proves that
the minimizer is unique almost everywhere for every density `α ≥ 0`, if almost every function `f θ`
is convex and Lipschitz with a square integrable Lipschitz constant. The functions need no
derivatives. One activation function is the case of one type.

The mean value is convex in the law of the path, and the entropy is strictly convex in the law
(`EntropyStrictConvexity.lean`). So the minimizer is unique, and it does not matter whether the
functions `f θ` are affine. The functional may have one more term `∫ g(p(u)) du`, which is linear in
the law of the path. The energy of a mixed `p`-spin model gives such a term.

If `f θ` is not affine, then `V_{f θ}` is strictly convex in the law on the paths below any `v < 1`,
because the last part of the recursion smooths `f θ`. So the mean over the types is strictly convex,
unless almost every `f θ` is affine.

## Main results

* `SpinGlasses.IsIntegrableActivation.ae_eq_of_add_integral_comp_add_isingEntropy_le`: two
  minimizers are equal almost everywhere, for random activation functions and a term that is linear
  in the law of the path.
* `SpinGlasses.IsIntegrableActivation.exists_forall_add_isingEntropy_eq_isingParisiValue_iff`: this
  problem has exactly one minimizer.
* `SpinGlasses.IsIntegrableActivation.integral_monotonePathRecursion_lt_of_map_eq`: the mean value
  is strictly convex in the law of the path.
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

/-- **The mean value is convex in the law of the path,** at the midpoint of two laws, if almost
every activation function is convex and Lipschitz. -/
theorem integral_monotonePathRecursion_le_of_map_eq (h : IsIntegrableActivation ν f) [SFinite ν]
    (hf : ∀ᵐ θ ∂ν, LipschitzWith (K θ) (f θ)) (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ))
    {q p p' : ℝ → ℝ} (hq : IsMonotonePath 1 q) (hp : IsMonotonePath 1 p) (hp' : IsMonotonePath 1 p')
    (hlaw : 𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p']) :
    ∫ θ, monotonePathRecursion (f θ) 1 q ∂ν ≤
      1 / 2 * (∫ θ, monotonePathRecursion (f θ) 1 p ∂ν) +
        1 / 2 * ∫ θ, monotonePathRecursion (f θ) 1 p' ∂ν := by
  have hi {r : ℝ → ℝ} (hr : IsMonotonePath 1 r) := h.integrable_monotonePathRecursion hr
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi hp).const_mul _)
    ((hi hp').const_mul _)]
  refine integral_mono_ae (hi hq) (((hi hp).const_mul _).add ((hi hp').const_mul _)) ?_
  filter_upwards [hf, hconv] with θ h1 h2
  exact monotonePathRecursion_le_half_add h1 h2 hq hp hp' hlaw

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

/-- **Two minimizers are equal almost everywhere, for random convex activation functions and a term
that is linear in the law of the path.** Let almost every activation function be convex and
Lipschitz, with square integrable Lipschitz constants, and let `g` be Lipschitz on `[0, 1]`. Let `P`
be a lower bound of `α ∫ V_{f θ}(q) ∂ν + ∫ g(q(u)) du + S(q)` over the monotone paths, with `α ≥ 0`.
If the functional is at most `P` at the paths `p` and `p'`, then `p = p'` almost everywhere. For
`g = (ξ(1) - ξ) / 2` the new term is the one of a Gaussian energy with the covariance `N ξ(R)`. The
case `ν = 0` is the one without a perceptron. -/
theorem ae_eq_of_add_integral_comp_add_isingEntropy_le (h : IsIntegrableActivation ν f) [SFinite ν]
    (hK : Integrable (fun θ => (K θ : ℝ) ^ 2) ν) (hf : ∀ᵐ θ ∂ν, LipschitzWith (K θ) (f θ))
    (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ)) (hα : 0 ≤ α) {g : ℝ → ℝ} {C : ℝ≥0}
    (hg : LipschitzOnWith C g (Icc 0 1)) {P : ℝ}
    (hP : ∀ q, IsMonotonePath 1 q → (P : EReal) ≤ ((α * (∫ θ, monotonePathRecursion (f θ) 1 q ∂ν) +
      ∫ u in (0 : ℝ)..1, g (q u) : ℝ) : EReal) + isingEntropy q)
    {p p' : ℝ → ℝ} (hp : IsMonotonePath 1 p) (hp' : IsMonotonePath 1 p')
    (hpP : ((α * (∫ θ, monotonePathRecursion (f θ) 1 p ∂ν) + ∫ u in (0 : ℝ)..1, g (p u) : ℝ) :
      EReal) + isingEntropy p ≤ P)
    (hpP' : ((α * (∫ θ, monotonePathRecursion (f θ) 1 p' ∂ν) + ∫ u in (0 : ℝ)..1, g (p' u) : ℝ) :
      EReal) + isingEntropy p' ≤ P) : p =ᵐ[volume.restrict (Ioo 0 1)] p' := by
  refine ae_eq_of_add_isingEntropy_le_of_forall_le_half_add
    (V := fun q => α * (∫ θ, monotonePathRecursion (f θ) 1 q ∂ν) + ∫ u in (0 : ℝ)..1, g (q u))
    (C := α * ((∫ θ, (K θ : ℝ) ^ 2 ∂ν) / 2) + C) (by positivity) (fun q q' hq hq' => ?_)
    (fun q r r' hq hr hr' hlaw => ?_) hP hp hp' hpP hpP'
  · have h1 := mul_le_mul_of_nonneg_left (h.abs_integral_monotonePathRecursion_sub_le hK hf hq hq')
      hα
    have hs (x : ℝ) : α * |x| = |α * x| := by rw [abs_mul, abs_of_nonneg hα]
    rw [hs, mul_sub, ← mul_assoc] at h1
    have h2 : |(∫ u in (0 : ℝ)..1, g (q' u)) - ∫ u in (0 : ℝ)..1, g (q u)| ≤
        C * ∫ u in (0 : ℝ)..1, |q' u - q u| := by
      rw [← intervalIntegral.integral_sub (hq'.intervalIntegrable_comp hg.continuousOn)
        (hq.intervalIntegrable_comp hg.continuousOn), ← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
        (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
          ((hq'.intervalIntegrable_comp hg.continuousOn).sub
            (hq.intervalIntegrable_comp hg.continuousOn)).abs
          ((hq'.intervalIntegrable.sub hq.intervalIntegrable).abs.const_mul _) fun u hu => ?_)
      simpa only [Real.dist_eq] using hg.dist_le_mul _ (hq'.mem_Icc u hu) _ (hq.mem_Icc u hu)
    rw [add_mul, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have h1 := mul_le_mul_of_nonneg_left (h.integral_monotonePathRecursion_le_of_map_eq hf hconv hq
      hr hr' hlaw) hα
    rw [integral_comp_eq_add_of_map_eq_add hq hr hr' one_half_pos.le one_half_pos.le hlaw
      (hr.integrable_map_of_continuousOn hg.continuousOn)
      (hr'.integrable_map_of_continuousOn hg.continuousOn)]
    linarith

/-- **The variational problem with a term that is linear in the law has exactly one minimizer,** for
random convex activation functions `f θ` and a Lipschitz function `g`. The function `W` is the
functional `α ∫ V_{f θ}(q) ∂ν + ∫ g(q(u)) du` at the step paths `q`, and `isingParisiValue W` is the
variational value. A monotone path attains this value if and only if it is equal to `p` almost
everywhere. -/
theorem exists_forall_add_isingEntropy_eq_isingParisiValue_iff (h : IsIntegrableActivation ν f)
    [SFinite ν] (hK : Integrable (fun θ => (K θ : ℝ) ^ 2) ν)
    (hf : ∀ᵐ θ ∂ν, LipschitzWith (K θ) (f θ)) (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ))
    (hα : 0 ≤ α) {g : ℝ → ℝ} {C : ℝ≥0} (hg : LipschitzOnWith C g (Icc 0 1))
    {W : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ} (hW : ∀ k ζ q, IsStepPath k ζ q → q k ≤ 1 → W k ζ q =
      α * (∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν) + ∫ u in (0 : ℝ)..1, g (stepPath k ζ q u)) :
    ∃ p, IsMonotonePath 1 p ∧ ∀ q, IsMonotonePath 1 q →
      (((α * (∫ θ, monotonePathRecursion (f θ) 1 q ∂ν) + ∫ u in (0 : ℝ)..1, g (q u) : ℝ) : EReal) +
        isingEntropy q = isingParisiValue W ↔ q =ᵐ[volume.restrict (Ioo 0 1)] p) := by
  have hV : IsPathContinuous 1 fun q => α * (∫ θ, monotonePathRecursion (f θ) 1 q ∂ν) +
      ∫ u in (0 : ℝ)..1, g (q u) := fun _ _ hq hp hlim =>
    ((h.isPathContinuous_integral_monotonePathRecursion.const_mul α) hq hp hlim).add
      (isPathContinuous_integral_comp hg.continuousOn hq hp hlim)
  have e := hV.coe_isingParisiValue_eq_iInf (W := W) fun k ζ q hq hq1 => by
    rw [h.integral_monotonePathRecursion_stepPath hq hq1, hW k ζ q hq hq1]
  obtain ⟨p, hp, hpP⟩ := hV.exists_isMonotonePath_eq e.symm
  refine ⟨p, hp, fun q hq => ⟨fun hqP => h.ae_eq_of_add_integral_comp_add_isingEntropy_le hK hf
    hconv hα hg (fun q hq => e.trans_le (iInf₂_le q hq)) hq hp hqP.le hpP.le, fun hae => ?_⟩⟩
  rw [← hpP, isingEntropy_congr_ae hae]
  exact congrArg (fun x : ℝ => (x : EReal) + isingEntropy p) (hV.congr_ae hq hp hae)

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
  exact h.ae_eq_of_add_integral_comp_add_isingEntropy_le hK hf hconv hα (g := fun _ => 0)
    (LipschitzWith.const 0).lipschitzOnWith (by simpa using hP) hp hp' (by simpa using hpP.le)
      (by simpa using hpP'.le)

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
  have hi := integrable_and_integrable_exp_of_isBigO hf.continuous.measurable hf.isBigO_one_add_abs
  obtain ⟨p, hp, h⟩ :=
    exists_isMonotonePath_eq_perceptronParisiValue hf.continuous.measurable hi.1 hi.2 hα
  exact ⟨p, hp, h, fun p' hp' h' =>
    ae_eq_of_add_isingEntropy_eq_perceptronParisiValue hf hconv hα hp' hp h' h⟩

end SpinGlasses
