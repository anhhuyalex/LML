/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFreeEnergyLowerBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOverlapSlice
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherUpperBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpFiber
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtRotationLipschitz
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.FiniteLabelApproximation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationEntropy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationReplacement
import TauCeti.Probability.Distributions.Gaussian.Symmetry
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathContinuity
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RotationIncrement
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyTerms
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFieldUpperBound
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The lower bound for the free energy of the perceptron with a teacher

In the Ising perceptron with a teacher `τ`, the energy of the configuration `σ` for a pattern `(θ,
y)` is `f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`. This file proves a lower bound for the free energy
per spin for bounded measurable functions `f`. For every `s ∈ (-1, 1)` the bound is the infimum over
the paths `q` of `α 𝔼 V_{θ, z}((q - s²)⁺ / (1 - s²)) + S^s(q)`, where `V_{θ, z}` is the value of the
recursion for `y ↦ f θ z (s z + √(1 - s²) y)` and `S^s` is the conjugate of the field functional at
the magnetization `s`.

`TeacherFreeEnergyLowerBound.lean` has a bound for smooth functions of the residual field, in which
the overlap with the teacher is replaced by a constant `s`. It contains an infimum over the overlaps
near `s`, and it also holds with a penalty `N a (R - s)²` for the distance of the actual overlap `R`
from `s`, for one of finitely many large numbers `a`. Four steps are added here.

* The infimum over the paths is lower semicontinuous in the overlap, so the overlap `s` alone is
  enough.
* The function `y ↦ f θ z (s z + √(1 - s²) y)` is close in the mean to a smooth function `u` with
  compact support, so the bound is proved for `u` first.
* The energy of `u` at the overlap `R` differs from the energy at `s` by at most a constant times
  `N |R - s|`. For `|R - s| ≤ ρ` the penalty compensates this, and for the other configurations the
  penalty is larger than any change of the energy. So the bound holds for the configurations with
  `|R - s| ≤ ρ`. By `TeacherOverlapSlice.lean` it also holds for the few overlaps in
  `[s, s + 2 / N]`, up to an error that is small with `ρ`.
* The mean distance of `f` and `u` is continuous in the overlap, so it is small for the overlaps in
  `[s, s + 2 / N]` if `N` is large. There `u` can be replaced by `f`.

The free energy of all configurations is at least the free energy of these few overlaps.

## Main results

* `SpinGlasses.exists_pos_forall_le_stepPathConjugate_magnetization`: a lower bound for all paths at
  the overlap `s` holds up to `ε` for all overlaps near `s`.
* `SpinGlasses.eventually_le_integral_log_sum_exp_slice`: the lower bound for the configurations
  with an overlap in `[s, s + 2 / N]`, for all teachers.
* `SpinGlasses.eventually_le_integral_isingPatternFreeEnergy_teacher`: the lower bound for the free
  energy, for all teachers.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, treats the case without
  a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped ContDiff Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- **A lower bound at one magnetization holds up to `ε` near it.** Let `V` be a functional that is
continuous along monotone paths, let `|s| < 1`, and let `c ≤ V((q - s²)⁺ / (1 - s²)) + S^s(q)` for
all paths `q`, where `S^m` is the conjugate of the field functional at the magnetization `m`. Then
for all `m` close to `s` the same inequality holds with `m` in place of `s` and `c - ε` in place of
`c`, for all paths `q`. -/
theorem exists_pos_forall_le_stepPathConjugate_magnetization {V : (ℝ → ℝ) → ℝ}
    (hV : IsPathContinuous 1 V) {s c : ℝ} (hs : |s| < 1) (hc : ∀ q, IsMonotonePath 1 q →
      ((c - V fun u => max ((q u - s ^ 2) / (1 - s ^ 2)) 0 : ℝ) : EReal) ≤
        stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h s) q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, |s| + ρ < 1 ∧ ∀ m, |m - s| ≤ ρ → ∀ q, IsMonotonePath 1 q →
      ((c - ε - V fun u => max ((q u - m ^ 2) / (1 - m ^ 2)) 0 : ℝ) : EReal) ≤
        stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q := by
  have hs0 : 0 < 1 - |s| := sub_pos.2 hs
  by_contra! hcon
  have hρ (n : ℕ) : 0 < (1 - |s|) / ((n : ℝ) + 2) := by positivity
  have hρ1 (n : ℕ) : |s| + (1 - |s|) / ((n : ℝ) + 2) < 1 := by
    have := div_lt_self hs0 (by linarith [n.cast_nonneg (α := ℝ)] : (1 : ℝ) < (n : ℝ) + 2)
    linarith
  choose m hm q hq hlt using fun n => hcon _ (hρ n) (hρ1 n)
  have hms : Tendsto m atTop (𝓝 s) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hm ?_)
    exact (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).const_div_atTop _
  have hm1 (n) : m n ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (by
    linarith [abs_sub_abs_le_abs_sub (m n) s, hm n, hρ1 n])
  have hs1 : s ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 hs
  obtain ⟨φ, p, hφ, hp, hlim⟩ := exists_subseq_isMonotonePath_tendsto hq
  have hmφ := hms.comp hφ.tendsto_atTop
  have hVlim := hV (q := fun n u => max ((q (φ n) u - m (φ n) ^ 2) / (1 - m (φ n) ^ 2)) 0)
    (fun n => (hq (φ n)).max_sub_div (hm1 (φ n))) (hp.max_sub_div hs1)
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
      (((hlim u hu).sub (hmφ.pow 2)).div (tendsto_const_nhds.sub (hmφ.pow 2))
        (sub_pos.2 hs1).ne').max tendsto_const_nhds)
  have hle := stepPathConjugate_magnetizationFieldFunctional_le_of_tendsto (abs_lt.1 hs) hmφ
    (fun n => hq (φ n)) ((ae_restrict_mem measurableSet_Ioo).mono hlim)
    ((continuous_coe_real_ereal.tendsto _).comp (hVlim.const_sub (c - ε)))
    (.of_forall fun n => (hlt (φ n)).le)
  have := EReal.coe_le_coe_iff.1 ((hc p hp).trans hle)
  linarith

variable {Θ : Type} {f : Θ → ℝ → ℝ → ℝ} {u : Θ × ℝ → ℝ → ℝ} {B C K L R Z a r s δ ρ : ℝ}

/-- The energy of a pattern of the type `θ` at the field `z` of the teacher and the field `w` of the
configuration, which is the function `u` of the residual field at the overlap `s`. -/
local notation "activationAt[" u ", " s "]" =>
  (fun θ z w => u (Prod.mk θ z) ((√(1 - s ^ 2))⁻¹ * (w - s * z)))

/-- The mean distance of `f` and `g` for a configuration with the overlap `t` with the teacher. -/
local notation "meanDist[" ν ", " f ", " g ", " t "]" =>
  ∫ p : _ × ℝ, ∫ y, |f (Prod.fst p) (Prod.snd p) (t * Prod.snd p + √(1 - t ^ 2) * y) -
    g (Prod.fst p) (Prod.snd p) (t * Prod.snd p + √(1 - t ^ 2) * y)| ∂gaussianReal 0 1
      ∂Measure.prod ν (gaussianReal 0 1)

/-- The function `activationAt[u, s]` is Lipschitz in the field of the configuration. -/
private theorem abs_activationAt_sub_le (hu : ∀ p, Differentiable ℝ (u p))
    (hL : ∀ p y, |deriv (u p) y| ≤ L) (s : ℝ) (θ : Θ) (z y y' : ℝ) :
    |activationAt[u, s] θ z y - activationAt[u, s] θ z y'| ≤ L * (√(1 - s ^ 2))⁻¹ * |y - y'| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (fun x _ => hu (θ, z) x)
    (fun x _ => hL (θ, z) x) convex_univ (mem_univ ((√(1 - s ^ 2))⁻¹ * (y' - s * z)))
      (mem_univ ((√(1 - s ^ 2))⁻¹ * (y - s * z)))
  rwa [← mul_sub, sub_sub_sub_cancel_right, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), ← mul_assoc] at h

/-- The energy of one pattern is Lipschitz in the overlap at `s`, uniformly in the pattern. -/
private theorem exists_forall_abs_activationAt_sub_le (hu : ∀ p, Differentiable ℝ (u p))
    (hK : ∀ p y, |u p y| ≤ K) (hL : ∀ p y, |deriv (u p) y| ≤ L) (hR : ∀ p y, R < |y| → u p y = 0)
    (hZ : ∀ p : Θ × ℝ, Z < |p.2| → ∀ y, u p y = 0) (hs : |s| < 1) :
    ∃ C, 0 ≤ C ∧ ∀ (θ : Θ) z t x,
      |activationAt[u, s] θ z (t * z + √(1 - t ^ 2) * x) - u (θ, z) x| ≤ C * |t - s| := by
  have h0 : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one s).2 hs))
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_comp_correlation_sub_le K (L * (√(1 - s ^ 2))⁻¹)
    (√(1 - s ^ 2) * R + Z) Z hs
  refine ⟨C, hC0, fun θ z t x => ?_⟩
  by_cases hz : |z| ≤ Z
  · have h := hC (activationAt[u, s] θ z) (fun _ => hK _ _)
      (abs_activationAt_sub_le hu hL s θ z) (fun y hy => ?_) z hz t x
    · beta_reduce at h ⊢
      rwa [add_sub_cancel_left, inv_mul_cancel_left₀ h0.ne'] at h
    · refine hR _ _ ?_
      rw [abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_eq_div, lt_div_iff₀' h0]
      have h1 : |s * z| ≤ Z := (abs_mul _ _).trans_le
        ((mul_le_of_le_one_left (abs_nonneg z) hs.le).trans hz)
      linarith [abs_sub_abs_le_abs_sub y (s * z)]
  · have h1 := hZ (θ, z) (not_le.1 hz)
    beta_reduce
    rw [h1, h1, sub_zero, abs_zero]
    positivity

/-- **The free energy at the overlap `s`, with a penalty, is a lower bound for the free energy of
the configurations with an overlap `R` near `s`,** for given patterns. For `|R - s| ≤ ρ` the penalty
`a (R - s)²` per spin compensates the change of the overlap in the Lipschitz function `u`. For the
other configurations the penalty is so large that their weights can be neglected. -/
private theorem log_sum_exp_penalty_le {N M : ℕ} (hN : N ≠ 0)
    (hC : ∀ (θ : Θ) z t x,
      |activationAt[u, s] θ z (t * z + √(1 - t ^ 2) * x) - u (θ, z) x| ≤ C * |t - s|)
    (hC0 : 0 ≤ C) (hu : ∀ p y, |u p y| ≤ B) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hM : (M : ℝ) / N ≤ r) (hB : 0 ≤ B) (ha : 0 < a) (hρ : 2 / N ≤ ρ)
    (haρ : 2 * r * B + Real.log 2 ≤ a * ρ ^ 2)
    (τ : Fin N → ℤˣ) [Nonempty nonTeacher[N, τ]] (x : Fin M → (Θ × ℝ) × (Fin N → ℝ)) :
    Real.log (∑ σ : nonTeacher[N, τ], Real.exp (residualEnergy[N, u, τ, x, σ.val] +
        N * -(a * (overlap[N, τ, σ.val] - s) ^ 2))) ≤
      Real.log (∑ σ : overlapSlice[N, τ, s - ρ, s + ρ],
        Real.exp (∑ i, resampledEnergy[N, activationAt[u, s], τ] σ.val (x i))) +
          (Real.log 2 + N * ((r * C) ^ 2 / (4 * a))) := by
  have hN' : (0 : ℝ) < N := by positivity
  have hM' := (div_le_iff₀ hN').1 hM
  have hρ0 : 0 ≤ ρ := (by positivity : 0 ≤ 2 / (N : ℝ)).trans hρ
  obtain ⟨σ₀, hσ₀⟩ := exists_overlap_mem_Icc hN τ hs
  refine log_sum_exp_le_add_of_injective_subtype
    (p := fun σ : nonTeacher[N, τ] => |overlap[N, τ, σ.val] - s| ≤ ρ)
    (φ := fun σ => (⟨σ.val.val, by linarith [(abs_le.1 σ.property).1],
      by linarith [(abs_le.1 σ.property).2]⟩ : overlapSlice[N, τ, s - ρ, s + ρ]))
    (fun σ₁ σ₂ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))) (by positivity)
    (b := ⟨σ₀, by linarith [hσ₀.1], by linarith [hσ₀.2]⟩) (fun σ => ?_) fun σ hσ => ?_
  · set t := overlap[N, τ, σ.val.val] with ht
    have ht2 : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).2 σ.val.property
    have h1 (i) : u (x i).1 residualField[N, τ, t, σ.val.val, (x i).2] -
          C * |t - s| ≤ resampledEnergy[N, activationAt[u, s], τ] σ.val.val (x i) := by
      have h := neg_le_of_abs_le
        (hC (x i).1.1 (x i).1.2 t residualField[N, τ, t, σ.val.val, (x i).2])
      rw [sqrt_mul_residualField ht2] at h
      simp only [← ht]
      linarith
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_sub_distrib, Fin.sum_const, nsmul_eq_mul] at h2
    have h3 : (M : ℝ) * (C * |t - s|) ≤ N * (a * (t - s) ^ 2 + (r * C) ^ 2 / (4 * a)) := by
      calc _ ≤ r * N * (C * |t - s|) := mul_le_mul_of_nonneg_right hM' (by positivity)
        _ = N * (r * C * |t - s|) := by ring
        _ ≤ N * ((2 * a * |t - s| ^ 2 + (2 * a)⁻¹ * (r * C) ^ 2) / 2) := by
            rw [mul_comm (r * C)]
            exact mul_le_mul_of_nonneg_left (mul_le_half_mul_add_inv_mul (by positivity)) hN'.le
        _ = _ := by rw [sq_abs]; field_simp; ring
    linarith
  · have h1 := le_of_abs_le (abs_residualEnergy_le hu τ σ.val x)
    have h2 : -(M * B) ≤ ∑ i, resampledEnergy[N, activationAt[u, s], τ] σ₀ (x i) := by
      simpa using Finset.card_nsmul_le_sum Finset.univ _ (-B) fun i _ =>
        neg_le_of_abs_le (hu _ _ : |resampledEnergy[N, activationAt[u, s], τ] σ₀ (x i)| ≤ B)
    have h3 : a * ρ ^ 2 ≤ a * (overlap[N, τ, σ.val] - s) ^ 2 := by
      rw [← sq_abs (overlap[N, τ, σ.val] - s)]
      gcongr
      exact (not_le.1 hσ).le
    have h4 := mul_le_mul_of_nonneg_left (haρ.trans h3) hN'.le
    have h5 := mul_le_mul_of_nonneg_right hM' hB
    have h6 := log_card_nonTeacher_le τ
    linarith

variable [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- The activation function `activationAt[u, s]` is measurable. -/
private theorem measurable_activationAt (hu : Measurable (uncurry u)) (s : ℝ) :
    Measurable fun p : Θ × ℝ × ℝ => activationAt[u, s] p.1 p.2.1 p.2.2 :=
  hu.comp (by fun_prop : Measurable fun p : Θ × ℝ × ℝ =>
    ((p.1, p.2.1), (√(1 - s ^ 2))⁻¹ * (p.2.2 - s * p.2.1)))

/-- **The mean free energy at the overlap `s`, with a penalty,** is a lower bound for the mean free
energy of the configurations with an overlap in `[s - ρ, s + ρ]`. -/
private theorem integral_log_sum_exp_penalty_le {N M : ℕ} (hN : N ≠ 0)
    (hum : Measurable (uncurry u))
    (hC : ∀ (θ : Θ) z t x,
      |activationAt[u, s] θ z (t * z + √(1 - t ^ 2) * x) - u (θ, z) x| ≤ C * |t - s|)
    (hC0 : 0 ≤ C) (hu : ∀ p y, |u p y| ≤ B) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hM : (M : ℝ) / N ≤ r) (hB : 0 ≤ B) (ha : 0 < a) (hρ : 2 / N ≤ ρ)
    (haρ : 2 * r * B + Real.log 2 ≤ a * ρ ^ 2) (τ : Fin N → ℤˣ) [Nonempty nonTeacher[N, τ]] :
    ∫ x, Real.log (∑ σ : nonTeacher[N, τ], Real.exp (residualEnergy[N, u, τ, x, σ.val] +
        N * -(a * (overlap[N, τ, σ.val] - s) ^ 2)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) ≤
      (∫ x, Real.log (∑ σ : overlapSlice[N, τ, s - ρ, s + ρ],
        Real.exp (∑ i, teacherEnergy[N, activationAt[u, s], τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])) +
            (Real.log 2 + N * ((r * C) ^ 2 / (4 * a))) := by
  have hgm := measurable_activationAt hum s
  rw [← integral_log_sum_exp_mem_resampled_eq (f := activationAt[u, s]) hgm hN M τ (Icc _ _)]
  have hI := integrable_log_sum_exp fun σ : overlapSlice[N, τ, s - ρ, s + ρ] =>
    integrable_finsetSum (μ := Measure.pi fun _ : Fin M =>
      typedPatternLaw[ν.prod (gaussianReal 0 1), N]) Finset.univ fun i _ =>
        Integrable.of_bound
          (((measurable_resampledEnergy (f := activationAt[u, s]) hgm τ σ.val).comp
          (measurable_pi_apply i)).aestronglyMeasurable) B (.of_forall fun _ => hu _ _)
  refine (integral_mono (integrable_log_sum_exp fun σ : nonTeacher[N, τ] =>
    integrable_add_const_iff.2 (integrable_residualEnergy hum hu (ν.prod (gaussianReal 0 1)) M τ
      σ.val)) (hI.add (integrable_const _)) fun x =>
        log_sum_exp_penalty_le hN hC hC0 hu hs hM hB ha hρ haρ τ x).trans_eq ?_
  rw [integral_add' hI (integrable_const _), integral_const, probReal_univ, one_smul]
  rfl

/-- **Replacement of the activation at one overlap.** If the mean distance of two bounded functions
is at most `δ` for all overlaps in `[b, b']`, then the mean free energies of the configurations with
these overlaps differ by at most `exp (2 B) M δ`. -/
private theorem integral_log_sum_exp_slice_le_of_meanDist_le {g : Θ → ℝ → ℝ → ℝ} {N : ℕ}
    (hN : N ≠ 0) (M : ℕ) (hfm : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hgm : Measurable fun p : Θ × ℝ × ℝ => g p.1 p.2.1 p.2.2) (hf : ∀ θ z y, |f θ z y| ≤ B)
    (hg : ∀ θ z y, |g θ z y| ≤ B) {b b' : ℝ}
    (hδ : ∀ t ∈ Icc b b', meanDist[ν, f, g, t] ≤ δ) (τ : Fin N → ℤˣ)
    [Nonempty overlapSlice[N, τ, b, b']] :
    ∫ x, Real.log (∑ σ : overlapSlice[N, τ, b, b'],
        Real.exp (∑ i, teacherEnergy[N, g, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ≤
      (∫ x, Real.log (∑ σ : overlapSlice[N, τ, b, b'],
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])) + Real.exp (2 * B) * (M * δ) := by
  rw [← integral_log_sum_exp_mem_resampled_eq hgm hN M τ (Icc _ _),
    ← integral_log_sum_exp_mem_resampled_eq hfm hN M τ (Icc _ _)]
  have h := abs_integral_log_sum_exp_sub_le_of_integral_abs_sub_le
    (μ := fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N])
    (g := fun _ (σ : overlapSlice[N, τ, b, b']) => resampledEnergy[N, f, τ] σ.val)
    (g' := fun _ (σ : overlapSlice[N, τ, b, b']) => resampledEnergy[N, g, τ] σ.val)
    (fun _ σ => measurable_resampledEnergy hfm τ σ.val)
    (fun _ σ => measurable_resampledEnergy hgm τ σ.val) (fun _ _ _ => hf _ _ _)
    (fun _ _ _ => hg _ _ _) (δ := fun _ => δ) (fun i σ => ?_) 0
  · simp only [Pi.zero_apply, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith [(abs_le.1 h).1]
  · exact (integral_resampledEnergy (ν := ν) (f := fun θ z w => |f θ z w - g θ z w|)
      (continuous_abs.measurable.comp (hfm.sub hgm)) (C := B + B) (fun θ z y => by
        rw [abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hf _ _ _) (hg _ _ _))) hN τ σ.val).trans_le
          (hδ _ σ.property)

/-- **The types with a large field of the teacher can be neglected.** If a bounded function `G` is
close to a bounded function `F` in the mean, then so is the function that is `G` for `|p.2| ≤ n` and
zero otherwise, for some `n`. -/
private theorem exists_nat_integral_abs_sub_ite_lt {F G : Θ × ℝ → ℝ → ℝ}
    (hF : Measurable (uncurry F)) (hG : Measurable (uncurry G)) (hFB : ∀ p y, |F p y| ≤ B)
    (hGB : ∀ p y, |G p y| ≤ B)
    (h : ∫ p, ∫ y, |F p y - G p y| ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1) < δ) :
    ∃ n : ℕ, ∫ p, ∫ y, |F p y - if |p.2| ≤ n then G p y else 0|
      ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1) < δ := by
  have hdB (n : ℕ) (p) (y) : |F p y - if |p.2| ≤ n then G p y else 0| ≤ B + B := by
    refine (abs_sub _ _).trans (add_le_add (hFB _ _) ?_)
    split_ifs
    · exact hGB _ _
    · simpa using (abs_nonneg _).trans (hGB p y)
  have hlim : Tendsto (fun n : ℕ => ∫ p, ∫ y, |F p y - if |p.2| ≤ n then G p y else 0|
      ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1)) atTop (𝓝 (∫ p, ∫ y, |F p y - G p y|
          ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B + B) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · have hn : Measurable (uncurry fun (p : Θ × ℝ) y => if |p.2| ≤ n then G p y else 0) :=
        Measurable.ite (measurableSet_le (by fun_prop) measurable_const) hG measurable_const
      exact (continuous_abs.measurable.comp (hF.sub hn)).stronglyMeasurable
        |>.integral_prod_right'.aestronglyMeasurable
    · simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
        (f := fun y => |F p y - if |p.2| ≤ n then G p y else 0|)
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_abs]; exact hdB n p y)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|p.2|⌉₊] with n hn
      simp only [Nat.ceil_le.1 hn, ite_true]
  exact (hlim.eventually_lt_const h).exists

/-- **Approximation by a smooth function at the overlap `s`.** The function of the residual field at
the overlap `s` is close in the mean to a smooth function `u` that is zero for a large field `z` of
the teacher and for a large residual field, with the same bound. -/
private theorem exists_contDiff_integral_overlap_sub_lt
    (hfm : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (hf : ∀ θ z y, |f θ z y| ≤ B) (s : ℝ)
    (hδ : 0 < δ) : ∃ (u : Θ × ℝ → ℝ → ℝ) (R Z D : ℝ), Measurable (uncurry u) ∧
      (∀ p, ContDiff ℝ 3 (u p)) ∧ (∀ p y, R < ‖y‖ → u p y = 0) ∧
      (∀ p : Θ × ℝ, Z < |p.2| → ∀ y, u p y = 0) ∧ (∀ p y, ‖iteratedDeriv 3 (u p) y‖ ≤ D) ∧
      (∀ p y, |u p y| ≤ B) ∧ ∫ p, ∫ y, |f p.1 p.2 (s * p.2 + √(1 - s ^ 2) * y) - u p y|
        ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1) < δ := by
  have hFm := measurable_uncurry_overlap hfm s
  obtain ⟨K, τ, ψ, hτ, hψ, hψc, hψB, hle⟩ :=
    exists_measurable_label_contDiff_integral_integral_norm_sub_le (ν := ν.prod (gaussianReal 0 1))
      (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero) hFm.stronglyMeasurable
      (fun p y => hf _ _ _) (half_pos hδ)
  have hψm : Measurable (uncurry fun p => ψ (τ p)) :=
    (measurable_from_prod_countable_right fun k => (hψ k).continuous.measurable :
      Measurable (uncurry ψ)).comp (hτ.prodMap measurable_id)
  obtain ⟨n, hn⟩ := exists_nat_integral_abs_sub_ite_lt hFm hψm (fun p y => hf _ _ _)
    (fun p y => hψB _ _) (hle.trans_lt (half_lt_self hδ))
  obtain ⟨R, D, hR, hD⟩ :=
    HasCompactSupport.exists_forall_lt_norm_and_norm_iteratedDeriv_le hψc fun k => (hψ k).of_le
      (by norm_cast : ((3 : ℕ) : ℕ∞ω) ≤ ∞)
  refine ⟨fun p y => if |p.2| ≤ n then ψ (τ p) y else 0, R, n, max D 0,
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) hψm measurable_const,
    fun p => ?_, fun p y hy => by simp [hR _ y hy], fun p hp y => by simp [not_le.2 hp],
    fun p y => ?_, fun p y => ?_, hn⟩
  all_goals by_cases h : |p.2| ≤ n <;> simp only [h, ite_true, ite_false]
  · exact (hψ _).of_le (by norm_cast)
  · exact contDiff_const
  · exact (hD _ y).trans (le_max_left _ _)
  · simp
  · exact hψB _ _
  · simpa using (abs_nonneg _).trans (hψB (τ p) y)

/-- Near `s` the mean distance to `activationAt[u, s]` is at most `δ`, if it is less than `δ` at the
overlap `s`. -/
private theorem exists_pos_forall_meanDist_le
    (hfm : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (hum : Measurable (uncurry u))
    (hf : ∀ θ z y, |f θ z y| ≤ B) (hu : ∀ p y, |u p y| ≤ B)
    (hs : |s| < 1)
    (h : ∫ p, ∫ y, |f p.1 p.2 (s * p.2 + √(1 - s ^ 2) * y) - u p y|
      ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1) < δ) :
    ∃ ρ > 0, ∀ t, |t - s| ≤ ρ → meanDist[ν, f, activationAt[u, s], t] ≤ δ := by
  obtain ⟨θ₀⟩ := ν.nonempty_of_neZero
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf θ₀ 0 0)
  have hc : ContinuousAt (fun t => meanDist[ν, f, activationAt[u, s], t]) s :=
    tendsto_nhds_iff_seq_tendsto.2 fun t ht => tendsto_meanEnergy (ν := ν)
      (f := fun θ z w => |f θ z w - activationAt[u, s] θ z w|) (C := ⟨B + B, by positivity⟩)
      (continuous_abs.measurable.comp (hfm.sub (measurable_activationAt hum s)))
      (fun θ z y => (abs_abs _).trans_le ((abs_sub _ _).trans (add_le_add (hf _ _ _) (hu _ _))))
      ((sq_lt_one_iff_abs_lt_one s).2 hs) ht
  have h0 := Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one s).2 hs))
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_lt_const (by
    simpa only [add_sub_cancel_left, inv_mul_cancel_left₀ h0.ne'] using h))
  exact ⟨ρ / 2, half_pos hρ, fun t ht => (h1 (ht.trans_lt (half_lt_self hρ))).le⟩

/-- The variational inequality for `f` at the overlap `s` holds up to `|α| exp (2 B) δ` for a
function `u` with the mean distance `δ`. -/
private theorem coe_sub_le_stepPathConjugate_of_integral_abs_sub_le {α c : ℝ}
    (hfm : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (hf : ∀ θ z y, |f θ z y| ≤ B)
    (hum : Measurable (uncurry u)) (hu : ∀ p y, |u p y| ≤ B) (hs : |s| < 1)
    (hle : ∫ p, ∫ y, |f p.1 p.2 (s * p.2 + √(1 - s ^ 2) * y) - u p y|
      ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1) ≤ δ) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (hc : ((c - α * ∫ p, monotonePathRecursion (fun y => f p.1 p.2 (s * p.2 + √(1 - s ^ 2) * y)) 1
      (fun u => max ((q u - s ^ 2) / (1 - s ^ 2)) 0) ∂ν.prod (gaussianReal 0 1) : ℝ) : EReal) ≤
        stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h s) q) :
    ((c - |α| * (Real.exp (2 * B) * δ) - α * ∫ p, monotonePathRecursion (u p) 1
      (fun t => max ((q t - s ^ 2) / (1 - s ^ 2)) 0) ∂ν.prod (gaussianReal 0 1) : ℝ) : EReal) ≤
        stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h s) q := by
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) hc
  have hFm := measurable_uncurry_overlap hfm s
  have hrep := isActivationReplacement_of_abs_le (ν := ν.prod (gaussianReal 0 1)) hFm hum
    (fun p y => hf _ _ _) hu
  have h1 := hrep.abs_integral_monotonePathRecursion_sub_le (.of_abs_le hFm fun p y => hf _ _ _)
    (.of_abs_le hum hu)
    (hq.max_sub_div ((sq_lt_one_iff_abs_lt_one s).2 hs))
  rw [integral_prod _ hrep.integrable] at h1
  simp only [uncurry_apply_pair, integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hle
    (Real.exp_pos _).le)) (abs_nonneg α)
  rw [← abs_mul, mul_sub] at h2
  linarith [(abs_le.1 h2).1]

/-- **The bound for one system.** If the free energy per spin at the overlap `s` with a penalty is
at least `c`, and the five errors are at most `ε` per spin, then the free energy per spin of the
configurations with the overlap `s` is at least `c - 5 ε`, for every teacher. -/
private theorem sub_le_integral_log_sum_exp_slice {N M : ℕ} {c ε : ℝ} (hN : 4 ≤ N)
    (hfm : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (hum : Measurable (uncurry u))
    (hud : ∀ p, Differentiable ℝ (u p)) (hL : ∀ p y, |deriv (u p) y| ≤ L) (hL0 : 0 ≤ L)
    (hC : ∀ (θ : Θ) z t x,
      |activationAt[u, s] θ z (t * z + √(1 - t ^ 2) * x) - u (θ, z) x| ≤ C * |t - s|)
    (hC0 : 0 ≤ C) (hu : ∀ p y, |u p y| ≤ B) (hf : ∀ θ z y, |f θ z y| ≤ B)
    (hs : s ∈ Icc (-1 : ℝ) 1) (hδ0 : 0 ≤ δ)
    (hδ : ∀ t, |t - s| ≤ ρ → meanDist[ν, f, activationAt[u, s], t] ≤ δ)
    (hM : (M : ℝ) / N ≤ r) (hB : 0 ≤ B) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρ : 2 ≤ ρ * N) (haρ : 2 * r * B + Real.log 2 ≤ a * ρ ^ 2)
    (haε : (r * C) ^ 2 / (4 * a) ≤ ε) (hNε : (N : ℝ)⁻¹ * Real.log 2 ≤ ε)
    (hρε : ρ * (1 - Real.log ρ) ≤ ε)
    (hLε : 32 * (L * (√(1 - s ^ 2))⁻¹) * (√r * √ρ) * √(2 + r) ≤ ε)
    (hδε : Real.exp (2 * B) * (r * δ) ≤ ε)
    (h : c ≤ (N : ℝ)⁻¹ * ∫ x, Real.log (∑ σ : nonTeacher[N, fun _ => (1 : ℤˣ)], Real.exp (
      residualEnergy[N, u, fun _ => (1 : ℤˣ), x, σ.val] +
        N * -(a * (overlap[N, fun _ => (1 : ℤˣ), σ.val] - s) ^ 2)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N]))
    (τ : Fin N → ℤˣ) : c - 5 * ε ≤ (N : ℝ)⁻¹ *
      ∫ x, Real.log (∑ σ : overlapSlice[N, τ, s, s + 2 / N],
      Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  have hN0 : N ≠ 0 := by omega
  have hN' : (0 : ℝ) < N := by positivity
  have hr0 : 0 ≤ r := (by positivity : 0 ≤ (M : ℝ) / N).trans hM
  have := nonempty_nonTeacher_of_four_le hN (fun _ : Fin N => (1 : ℤˣ))
  rw [integral_log_sum_exp_mem_teacher_eq hfm M τ (fun _ => 1) (Icc _ _)]
  obtain ⟨σ₀, hσ₀⟩ := exists_overlap_mem_Icc hN0 (fun _ => 1) hs
  have : Nonempty overlapSlice[N, fun _ => (1 : ℤˣ), s, s + 2 / N] := ⟨⟨σ₀, hσ₀⟩⟩
  have hNρ : 2 / (N : ℝ) ≤ ρ := (div_le_iff₀ hN').2 hρ
  have hgm := measurable_activationAt hum s
  have h1 := integral_log_sum_exp_penalty_le (ν := ν) (M := M) hN0 hum hC hC0 hu hs hM hB ha hNρ haρ
    fun _ : Fin N => (1 : ℤˣ)
  have h2 := integral_log_sum_exp_window_le_slice (ν := ν) (M := M) (f := activationAt[u, s]) hgm
    (fun _ _ _ => hu _ _) (by positivity) (abs_activationAt_sub_le hud hL s) hs hρ0 hρ1 hρ
    fun _ : Fin N => (1 : ℤˣ)
  have h3 := integral_log_sum_exp_slice_le_of_meanDist_le (ν := ν) (g := activationAt[u, s]) hN0 M
    hfm hgm hf (fun _ _ _ => hu _ _) (b := s) (b' := s + 2 / N) (fun t ht => hδ t (by
      rw [abs_of_nonneg (sub_nonneg.2 ht.1)]
      linarith only [ht.2, hNρ])) fun _ : Fin N => (1 : ℤˣ)
  have hM' := (div_le_iff₀ hN').1 hM
  have e1 : 32 * (L * (√(1 - s ^ 2))⁻¹) * (√M * √ρ) * √(1 + N + M) ≤ N * ε := by
    have h4 : √(M : ℝ) * √(1 + N + M) ≤ N * (√r * √(2 + r)) := by
      have h5 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN0
      calc _ ≤ √(r * N) * √((2 + r) * N) := by gcongr; linarith
        _ = √(N : ℝ) * √N * (√r * √(2 + r)) := by
          rw [Real.sqrt_mul hr0, Real.sqrt_mul (by positivity)]
          ring
        _ = _ := by rw [Real.mul_self_sqrt hN'.le]
    calc _ = 32 * (L * (√(1 - s ^ 2))⁻¹) * √ρ * (√M * √(1 + N + M)) := by ring
      _ ≤ 32 * (L * (√(1 - s ^ 2))⁻¹) * √ρ * (N * (√r * √(2 + r))) := by gcongr
      _ = N * (32 * (L * (√(1 - s ^ 2))⁻¹) * (√r * √ρ) * √(2 + r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLε hN'.le
  have e2 : Real.exp (2 * B) * (M * δ) ≤ N * ε := by
    calc _ ≤ Real.exp (2 * B) * (r * N * δ) := by gcongr
      _ = N * (Real.exp (2 * B) * (r * δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hδε hN'.le
  have e3 := mul_le_mul_of_nonneg_left haε hN'.le
  have e4 := mul_le_mul_of_nonneg_left hρε hN'.le
  rw [inv_mul_le_iff₀ hN'] at hNε
  rw [le_inv_mul_iff₀ hN'] at h ⊢
  linarith only [h, h1, h2, h3, e1, e2, e3, e4, hNε]

/-- A large strength `a` of the penalty makes the error small and removes the other overlaps. -/
private theorem exists_forall_penalty_bounds (b x : ℝ) {ε : ℝ} (hε : 0 < ε) (hx : 0 ≤ x)
    (hρ : 0 < ρ) : ∃ K₁, ∀ a ≥ K₁, 0 < a ∧ b ^ 2 / (4 * a) ≤ ε ∧ x ≤ a * ρ ^ 2 := by
  refine ⟨b ^ 2 / (4 * ε) + x / ρ ^ 2 + 1, fun a ha => ?_⟩
  have h1 : 0 ≤ b ^ 2 / (4 * ε) := by positivity
  have h2 : 0 ≤ x / ρ ^ 2 := by positivity
  have ha0 : 0 < a := by linarith
  refine ⟨ha0, ?_, (div_le_iff₀ (by positivity)).1 (by linarith)⟩
  have h3 := (div_le_iff₀ (by positivity)).1 (by linarith : b ^ 2 / (4 * ε) ≤ a)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The cost per spin of the change of the overlap by `ρ` tends to zero as `ρ → 0`. -/
private theorem exists_pos_window_bounds (b : ℝ) {ρ₀ ε : ℝ} (hρ₀ : 0 < ρ₀) (hε : 0 < ε) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ ≤ 1 ∧ ρ * (1 - Real.log ρ) ≤ ε ∧ b * √ρ ≤ ε := by
  have h1 : Tendsto (fun ρ : ℝ => ρ * (1 - Real.log ρ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuous_id.sub Real.continuous_mul_log).tendsto (0 : ℝ)
    simp only [Pi.sub_apply, id, zero_mul, sub_zero] at h
    exact (h.mono_left nhdsWithin_le_nhds).congr fun ρ => by
      simp only [Pi.sub_apply, id]
      ring
  have h2 : Tendsto (fun ρ : ℝ => b * √ρ) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.const_mul b).tendsto 0
    simp only [Real.sqrt_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioc 0 ρ₀ := Ioc_mem_nhdsGT hρ₀
  have h4 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  obtain ⟨ρ, h3, h4, h5, h6⟩ := ((h1.eventually_le_const hε).and
    ((h2.eventually_le_const hε).and (h3.and h4))).exists
  exact ⟨ρ, h5.1, h5.2, h6.2, h3, h4⟩

/-- **A lower bound for the free energy at one overlap with the teacher.** The energy of `σ` for the
pattern `(θ, y)` is `f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`, where `τ` is the teacher and `f` is
bounded and measurable. Let `|s| < 1`, and let `S^s` be the conjugate of the field functional at the
magnetization `s`. If the number `c` is at most `log 2 + α 𝔼 V_{θ, z}((q - s²)⁺ / (1 - s²)) +
S^s(q)` for every path `q`, where `V_{θ, z}` is the value of the recursion for the function `y ↦ f θ
z (s z + √(1 - s²) y)`, then already the configurations with an overlap in `[s, s + 2 / N]` have a
mean free energy per spin of at least `c - ε`, for large `N` and `M / N` close to `α`, and for all
teachers. -/
theorem eventually_le_integral_log_sum_exp_slice {α : ℝ}
    (hfm : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (hf : ∀ θ z y, |f θ z y| ≤ B)
    (hs : |s| < 1) {c : ℝ} (hc : ∀ q, IsMonotonePath 1 q → ((c - (Real.log 2 +
      α * ∫ p, monotonePathRecursion (fun y => f p.1 p.2 (s * p.2 + √(1 - s ^ 2) * y)) 1
        (fun u => max ((q u - s ^ 2) / (1 - s ^ 2)) 0) ∂ν.prod (gaussianReal 0 1)) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h s) q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ × ℕ in comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α),
      ∀ τ : Fin q.1 → ℤˣ, c - ε ≤ (q.1 : ℝ)⁻¹ * ∫ x, Real.log (
        ∑ σ : overlapSlice[q.1, τ, s, s + 2 / q.1],
          Real.exp (∑ i, teacherEnergy[q.1, f, τ] σ.val (x i)))
            ∂(Measure.pi fun _ : Fin q.2 => typedPatternLaw[ν, q.1]) := by
  obtain ⟨θ₀⟩ := ν.nonempty_of_neZero
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf θ₀ 0 0)
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, Real.exp (2 * B) * ((|α| + 1) * δ) = ε / 8 :=
    ⟨ε / 8 / (Real.exp (2 * B) * (|α| + 1)), by positivity, by field_simp⟩
  obtain ⟨u, R, Z, D, hum, hu3, huR, huZ, huD, huB, hle⟩ :=
    exists_contDiff_integral_overlap_sub_lt (ν := ν) hfm hf s hδ
  obtain ⟨K, L, -, -, hL, -⟩ := exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hu3 huR
    huD
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL (θ₀, 0) 0)
  have hud (p) : Differentiable ℝ (u p) := (hu3 p).differentiable (by norm_num)
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_activationAt_sub_le hud huB hL huR huZ hs
  obtain ⟨ρ₀, hρ₀, hdist⟩ := exists_pos_forall_meanDist_le (ν := ν) (δ := δ) hfm hum hf huB hs hle
  obtain ⟨ρ, hρ, hρρ₀, hρ1, hρε, hLε⟩ := exists_pos_window_bounds
    (32 * (L * (√(1 - s ^ 2))⁻¹) * √(|α| + 1) * √(2 + (|α| + 1))) hρ₀
      (by positivity : 0 < ε / 8)
  have hαδ : |α| * (Real.exp (2 * B) * δ) ≤ ε / 8 := by
    linarith [mul_pos (Real.exp_pos (2 * B)) hδ]
  obtain ⟨ρ₁, hρ₁, hsρ, hcρ⟩ := exists_pos_forall_le_stepPathConjugate_magnetization
    (c := c - Real.log 2 - |α| * (Real.exp (2 * B) * δ))
    ((isPathContinuous_integral_monotonePathRecursion (ν := ν.prod (gaussianReal 0 1)) hum
      huB).const_mul α) hs (fun q hq => coe_sub_le_stepPathConjugate_of_integral_abs_sub_le hfm hf
        hum huB hs hle.le hq (by simpa only [sub_sub] using hc q hq)) (ε := ε / 8) (by positivity)
  obtain ⟨K₁, hK₁⟩ := exists_forall_penalty_bounds ((|α| + 1) * C)
    (2 * (|α| + 1) * B + Real.log 2) (by positivity : 0 < ε / 8) (by positivity) hρ
  obtain ⟨A, hA, h⟩ := exists_finset_eventually_exists_le_integral_log_sum_exp_penalty
    (ν := ν.prod (gaussianReal 0 1)) (α := α) (c := c - |α| * (Real.exp (2 * B) * δ) - ε / 8)
    hum hu3 huR huD huB hρ₁ hsρ (fun m hm q hq => le_trans (EReal.coe_le_coe_iff.2
      (le_of_eq (by ring)))
      (hcρ m hm q hq)) (ε := ε / 8) (by positivity) K₁
  obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 (tendsto_comap (f := fun q : ℕ × ℕ =>
    (q.1, (q.2 : ℝ) / q.1)) (x := atTop ×ˢ 𝓝 α))
  have h3 := tendsto_natCast_atTop_atTop (R := ℝ).comp h1
  filter_upwards [h, h1.eventually_ge_atTop 4, h2.eventually_le_const
    ((le_abs_self α).trans_lt (lt_add_one |α|)), h3.eventually_ge_atTop (2 / ρ),
      h3.eventually_ge_atTop (Real.log 2 / (ε / 8))] with ⟨N, M⟩ ⟨a, ha, hq⟩ hN hM hNρ hNε τ
  obtain ⟨ha0, haε, haρ⟩ := hK₁ a (hA a ha)
  have h4 := sub_le_integral_log_sum_exp_slice hN hfm hum hud hL hL0 hC hC0 huB hf
    ⟨(abs_lt.1 hs).1.le, (abs_lt.1 hs).2.le⟩ hδ.le (fun t ht => hdist t (ht.trans hρρ₀)) hM hB ha0
    hρ hρ1 ((div_le_iff₀' hρ).1 hNρ) haρ haε ?_ hρε (le_of_eq_of_le (by ring) hLε) hδε.le hq τ
  · exact le_trans (by linarith only [hαδ]) h4
  · rw [inv_mul_le_iff₀ (by positivity)]
    exact (div_le_iff₀ (by positivity)).1 hNε

/-- **A lower bound for the free energy with labels given by a teacher.** The number `c` is as in
`eventually_le_integral_log_sum_exp_slice`, but without the entropy `log 2`, because the free energy
contains the normalization `2^{-N}`. The mean free energy per spin is at least `c - ε` for large `N`
and `M / N` close to `α`, for all teachers. -/
theorem eventually_le_integral_isingPatternFreeEnergy_teacher {α : ℝ}
    (hfm : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (hf : ∀ θ z y, |f θ z y| ≤ B)
    (hs : |s| < 1) {c : ℝ} (hc : ∀ q, IsMonotonePath 1 q → ((c - α * ∫ p, monotonePathRecursion
      (fun y => f p.1 p.2 (s * p.2 + √(1 - s ^ 2) * y)) 1
        (fun u => max ((q u - s ^ 2) / (1 - s ^ 2)) 0) ∂ν.prod (gaussianReal 0 1) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h s) q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ × ℕ in comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α),
      ∀ τ : Fin q.1 → ℤˣ, c - ε ≤ (q.1 : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy
        teacherEnergy[q.1, f, τ] x ∂(Measure.pi fun _ : Fin q.2 => typedPatternLaw[ν, q.1]) := by
  obtain ⟨h1, -⟩ := tendsto_prod_iff'.1 (tendsto_comap (f := fun q : ℕ × ℕ =>
    (q.1, (q.2 : ℝ) / q.1)) (x := atTop ×ˢ 𝓝 α))
  filter_upwards [eventually_le_integral_log_sum_exp_slice (c := c + Real.log 2) hfm hf hs
    (fun q hq => by simpa only [add_comm (Real.log 2), add_sub_add_right_eq_sub] using hc q hq) hε,
      h1.eventually_ne_atTop 0] with ⟨N, M⟩ h hN τ
  have hN' : (0 : ℝ) < N := by positivity
  obtain ⟨σ₀, hσ₀⟩ := exists_overlap_mem_Icc hN τ ⟨(abs_lt.1 hs).1.le, (abs_lt.1 hs).2.le⟩
  have : Nonempty overlapSlice[N, τ, s, s + 2 / N] := ⟨⟨σ₀, hσ₀⟩⟩
  have hI (σ : Fin N → ℤˣ) := integrable_sum_teacherEnergy (ν := ν) hfm hf M τ σ
  have h2 := integral_log_sum_exp_le_add_of_injective
    (ν := Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])
    (E := fun x (σ : overlapSlice[N, τ, s, s + 2 / N]) =>
      ∑ i, teacherEnergy[N, f, τ] σ.val (x i))
    (H := fun x σ => -Real.log (2 ^ N) + ∑ i, teacherEnergy[N, f, τ] σ (x i))
    (fun σ => hI σ.val) (fun σ => integrable_const_add_iff.2 (hI σ)) Subtype.val_injective
    (k := N * Real.log 2) fun x σ => by
      rw [Real.log_pow, add_right_comm, neg_add_cancel, zero_add]
  have h3 := h τ
  simp only [isingPatternFreeEnergy_eq_log_sum_exp] at h2 h3 ⊢
  rw [le_inv_mul_iff₀ hN'] at h3 ⊢
  have h4 := h3.trans h2
  rw [← sub_le_iff_le_add] at h4
  exact (le_of_eq (by ring)).trans h4

end SpinGlasses
