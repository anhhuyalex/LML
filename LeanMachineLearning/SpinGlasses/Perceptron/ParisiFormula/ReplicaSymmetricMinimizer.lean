/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.VanishingSecondMoment
import LeanMachineLearning.ForMathlib.Topology.Semicontinuity.ERealAdd
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryLowDensity
public import TauCeti.Analysis.Convex.Function.Uniform
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingCurvature
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance

/-!
# The minimizer of the variational formula at low density

At a small density `α` of the patterns, the infimum in the variational formula for the perceptron is
attained at a constant path `c`, and the functional grows at least like `∫ (q - c)²` around `c`. So
the minimizer is unique. The condition on `α` does not need smoothness of `f`.

The proof has two parts. A path is compared with its mean in
`SpinGlasses.mul_stepPathRecursion_const_add_variance_le`. On the constant paths the functional is
strongly convex, because `S(c) - c² / 4` is convex and `V(c)` is convex up to a multiple of `c²`.

## Main results

* `SpinGlasses.exists_const_forall_add_mul_integral_sq_sub_le`: the general statement, for `f ≤ 0`
of bounded oscillation and a bound `L` of the second derivatives in the recursion of a smoothing.
* `SpinGlasses.IsMonotonePath.coe_add_mul_integral_sq_sub_le_of_forall_isStepPath`: growth of the
  functional passes from step paths to monotone paths.
* `SpinGlasses.IsMonotonePath.ae_eq_const_of_add_mul_integral_sq_sub_le`: uniqueness.
* `SpinGlasses.exists_const_forall_add_integral_sq_sub_le_of_concaveOn`: concave functions that are
  zero on `[τ, ∞)`, if `2 · 10⁹ (1 + τ²) α ≤ 1`.
* `SpinGlasses.exists_const_forall_add_integral_sq_sub_le_of_abs_le`: bounded measurable functions,
  if `500 exp (10 B) α ≤ 1`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Chapter 9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {C E L M α α₁ Λ c : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- The functional at the constant path `c`, as a real number. -/
local macro "Φ[" f:term ", " α:term ", " c:term "]" : term =>
  `($α * stepPathRecursion $f 1 1 (fun p => p) κ[$c] +
    (isingEntropy (stepPath 1 (fun p => p) κ[$c])).toReal)

/-- The functional at constant paths attains its minimum on `[0, 1 / 4]`. -/
private theorem exists_isMinOn_const (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (α : ℝ) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 4), IsMinOn (fun c => Φ[f, α, c]) (Icc 0 (1 / 4)) c := by
  have hS {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 4)) := (coe_toReal_isingEntropy_const
    ⟨hc.1, hc.2.trans_lt (by norm_num)⟩).symm
  exact LowerSemicontinuousOn.exists_isMinOn ⟨0, by norm_num⟩ isCompact_Icc
    (((continuousOn_stepPathRecursion_const hf hC (by norm_num)).const_mul
      α).lowerSemicontinuousOn.add
        ((lowerSemicontinuous_isingEntropy_const.lowerSemicontinuousOn _).ereal_toReal
          (fun _ hc => (hS hc).trans_ne (EReal.coe_ne_top _))
          fun _ hc => (hS hc).trans_ne (EReal.coe_ne_bot _)))

/-- The functional at constant paths is strongly convex on `[0, 1 / 4]`. -/
private theorem strongConvexOn_const (hα : 0 ≤ α) (hV : ConvexOn ℝ (Icc 0 (1 / 2))
      fun c => stepPathRecursion f 1 1 (fun p => p) κ[c] + M / 4 * c ^ 2) :
    StrongConvexOn (Icc 0 (1 / 4)) (2 * ((1 - α * M) / 4)) fun c => Φ[f, α, c] := by
  rw [strongConvexOn_iff_convex]
  have hs : Icc (0 : ℝ) (1 / 4) ⊆ Icc 0 (1 / 2) := Icc_subset_Icc_right (by norm_num)
  refine (((hV.subset hs (convex_Icc _ _)).smul hα).add
    (convexOn_toReal_isingEntropy_const_sub_sq (T := 1 / 4) (by norm_num))).congr fun c _ => ?_
  simp only [Pi.add_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  ring

/-- The growth of the functional, from the growth at constant paths. -/
private theorem coe_add_mul_integral_sq_sub_le (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hf0 : ∀ x, f x ≤ 0)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x, |deriv (deriv
      (parisiRecursion (fun x => Real.log (∫ ξ, Real.exp (f (x + √(1 - 1 / 2) * ξ))
        ∂gaussianReal 0 1)) r ζ δ)) x| ≤ L)
    (hα₁ : 0 < α₁) (hΛ : -(α₁ * Λ) ≤ perceptronParisiValue f α₁) (hΛ0 : 0 ≤ Λ) (hα : 0 ≤ α)
    (hαL : α * ((L ^ 2 + 4) * (1 + 8 * (Λ + α₁⁻¹))) < 1 / 4) (hc : c ∈ Icc (0 : ℝ) (1 / 4))
    (hΦ : Φ[f, α, c] ≤ 0) (hmin : ∀ m ∈ Icc (0 : ℝ) (1 / 4), Φ[f, α, c] +
      (1 - α * (L ^ 2 + 8 * L ^ 2 * (Λ + α₁⁻¹))) / 4 * (m - c) ^ 2 ≤ Φ[f, α, m])
    (h : IsStepPath k ζ q) (hq : q k ≤ 1) :
    ((Φ[f, α, c] + (1 / 4 - α * ((L ^ 2 + 4) * (1 + 8 * (Λ + α₁⁻¹)))) / 32 *
        ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 : ℝ) : EReal) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  have hO := isBigO_of_oscillation hC
  have hE := neg_add_inv_le_stepPathRecursion_const_half hf hO hα₁ hΛ
  have hinv := inv_pos.2 hα₁
  set m := ∫ u in (0 : ℝ)..1, stepPath k ζ q u with hm
  have hm01 := h.integral_mem_Icc
  have h0 : 0 ≤ α * (L ^ 2 * (1 + 8 * (Λ + α₁⁻¹))) := by positivity
  have h1 : 0 ≤ α * Λ := mul_nonneg hα hΛ0
  have h2 : 0 ≤ α * α₁⁻¹ := by positivity
  rw [h.integral_sub_sq_eq_add hm c]
  have hW : 0 ≤ ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  rcases le_or_gt m (1 / 4) with hm4 | hm4
  · have h3 := mul_stepPathRecursion_const_add_variance_le hf hC hf0 hL hE hα h hq hm hm4
    have h4 := hmin m ⟨hm01.1, hm4⟩
    rw [← coe_toReal_isingEntropy_const ⟨hm01.1, hm4.trans_lt (by norm_num)⟩, ← EReal.coe_add] at h3
    refine (EReal.coe_le_coe_iff.2 ?_).trans h3
    generalize ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - m) ^ 2 = W at hW ⊢
    have h5 : 0 ≤ α * L ^ 2 := by positivity
    have h6 : 0 ≤ α * L ^ 2 * (Λ + α₁⁻¹) := by positivity
    have h7 : (1 / 4 - α * ((L ^ 2 + 4) * (1 + 8 * (Λ + α₁⁻¹)))) / 32 * W ≤
        (1 / 4 - α * (L ^ 2 + 32 * (Λ + α₁⁻¹))) * W := mul_le_mul_of_nonneg_right (by linarith) hW
    have h8 : (1 / 4 - α * ((L ^ 2 + 4) * (1 + 8 * (Λ + α₁⁻¹)))) / 32 * (m - c) ^ 2 ≤
        (1 - α * (L ^ 2 + 8 * L ^ 2 * (Λ + α₁⁻¹))) / 4 * (m - c) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  · have hαα₁ : α * α₁⁻¹ ≤ 1 := by linarith
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (sub_le_stepPathRecursion_add_isingEntropy_of_lt
      hf hO hα hα₁ (by rwa [← div_eq_mul_inv, div_le_one hα₁] at hαα₁) hΛ h hq hm4)
    have h5 : (∫ u in (0 : ℝ)..1, (stepPath k ζ q u - m) ^ 2) + (m - c) ^ 2 ≤ 1 := by
      rw [← h.integral_sub_sq_eq_add hm c]
      have h6 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
        (f := fun u => (stepPath k ζ q u - c) ^ 2) fun u _ => by
          have h7 := h.stepPath_nonneg u
          have h8 := (h.stepPath_le u).trans hq
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩)
      rw [sub_zero, abs_one, mul_one] at h6
      exact (le_abs_self _).trans h6
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (1 / 4 -
      α * ((L ^ 2 + 4) * (1 + 8 * (Λ + α₁⁻¹)))) / 32 by linarith)
    linarith

/-- The growth of the functional at a constant minimizer, for the step paths. -/
private theorem exists_forall_stepPath_add_mul_integral_sq_sub_le (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hf0 : ∀ x, f x ≤ 0)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x, |deriv (deriv
      (parisiRecursion (fun x => Real.log (∫ ξ, Real.exp (f (x + √(1 - 1 / 2) * ξ))
        ∂gaussianReal 0 1)) r ζ δ)) x| ≤ L)
    (hα₁ : 0 < α₁) (hΛ : -(α₁ * Λ) ≤ perceptronParisiValue f α₁) (hα : 0 ≤ α)
    (hαL : α * ((L ^ 2 + 4) * (1 + 8 * (Λ + α₁⁻¹))) < 1 / 4) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 4), (perceptronParisiValue f α : EReal) =
        ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[c]) ∧
      ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ 1 →
        ((perceptronParisiValue f α + (1 / 4 - α * ((L ^ 2 + 4) * (1 + 8 * (Λ + α₁⁻¹)))) / 32 *
          ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 : ℝ) : EReal) ≤
          ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  have hO := isBigO_of_oscillation hC
  have hE := neg_add_inv_le_stepPathRecursion_const_half hf hO hα₁ hΛ
  have hV0 {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) := stepPathRecursion_nonpos hf hO hf0
    (isStepPath_const hc.1) (T := 1) (by simpa using hc.2)
  have hΦ0 : ∀ {a : ℝ}, 0 ≤ a → Φ[f, a, (0 : ℝ)] ≤ 0 := fun {a} ha => by
    have h : isingEntropy (stepPath 1 (fun p => p) κ[(0 : ℝ)]) = 0 := by
      simp only [ite_self, stepPath_const_zero, isingEntropy_zero]
    rw [h, EReal.toReal_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos ha (hV0 (by norm_num))
  have hcoe {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 4)) (a : ℝ) : ((Φ[f, a, c] : ℝ) : EReal) =
      ((a * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
    rw [EReal.coe_add, coe_toReal_isingEntropy_const ⟨hc.1, hc.2.trans_lt (by norm_num)⟩]
  have hle {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 4)) {a : ℝ} (ha : 0 ≤ a) :
      perceptronParisiValue f a ≤ Φ[f, a, c] := by
    rw [← EReal.coe_le_coe_iff, hcoe hc]
    exact perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hf hO ha
      (isStepPath_const hc.1) (by simpa using hc.2.trans (by norm_num))
  have hΛ0 : 0 ≤ Λ := by
    have h := hΛ.trans ((hle ⟨le_rfl, by norm_num⟩ hα₁.le).trans (hΦ0 hα₁.le))
    exact nonneg_of_mul_nonneg_right (by linarith) hα₁
  set E := Λ + α₁⁻¹ with hEdef
  have hE0 : 0 ≤ E := by positivity
  set M := (L ^ 2 + 4) * (1 + 8 * E) with hM
  obtain ⟨c, hc, hmin⟩ := exists_isMinOn_const hf hC α
  have hconv := strongConvexOn_const (M := L ^ 2 + 8 * L ^ 2 * E) hα
    (convexOn_stepPathRecursion_const_add_sq_of_oscillation hf hC hf0 (T := 1 / 2) (by norm_num)
      (fun s x => hL 1 _ _ (fun _ _ => by norm_num) x) (by norm_num) hE)
  suffices h : ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ 1 →
      ((Φ[f, α, c] + (1 / 4 - α * M) / 32 *
        ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 : ℝ) : EReal) ≤
        ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) by
    have hP : perceptronParisiValue f α = Φ[f, α, c] := by
      refine le_antisymm (hle hc hα) ?_
      rw [← EReal.coe_le_coe_iff, coe_perceptronParisiValue hf hO hα]
      refine le_iInf₂ fun k ζ => le_iInf₂ fun q hp => le_iInf fun hq =>
        (EReal.coe_le_coe_iff.2 ?_).trans (h k ζ q hp hq)
      exact le_add_of_nonneg_right (mul_nonneg (by linarith)
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _))
    refine ⟨c, hc, by rw [hP, hcoe hc], fun k ζ q hp hq => ?_⟩
    rw [hP]
    exact h k ζ q hp hq
  exact fun k ζ q h hq => coe_add_mul_integral_sq_sub_le hf hC hf0 hL hα₁ hΛ hΛ0 hα hαL hc
    ((hmin ⟨le_rfl, by norm_num⟩).trans (hΦ0 hα)) (fun m hm => by
      have h := UniformConvexOn.add_le_of_isMinOn hconv hc hmin hm
      rwa [mul_div_cancel_left₀ _ two_ne_zero, norm_sub_rev, Real.norm_eq_abs, sq_abs] at h) h hq

/-- The square of the distance of a monotone path to a constant is integrable. -/
theorem IsMonotonePath.intervalIntegrable_sq_sub {T : ℝ} {q : ℝ → ℝ} (hq : IsMonotonePath T q)
    (c : ℝ) : IntervalIntegrable (fun u => (q u - c) ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine .of_bound (by simp) ((hq.aemeasurable.sub_const c).pow_const 2).aestronglyMeasurable
    ((T + |c|) ^ 2) (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)
  have h := hq.mem_Icc u hu
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left
    (abs_le.2 ⟨by linarith [h.1, h.2], h.2⟩) _)) 2

/-- If monotone paths `p n` converge in mean to `q`, then their integrals converge. -/
theorem IsMonotonePath.tendsto_integral {T : ℝ} {q : ℝ → ℝ} (hq : IsMonotonePath T q)
    {p : ℕ → ℝ → ℝ} (hp : ∀ n, IsMonotonePath T (p n))
    (h : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |p n u - q u|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, p n u) atTop (𝓝 (∫ u in (0 : ℝ)..1, q u)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) h)
  rw [← intervalIntegral.integral_sub (hp n).intervalIntegrable hq.intervalIntegrable]
  exact intervalIntegral.abs_integral_le_integral_abs zero_le_one

/-- **Convergence of the second moments:** if monotone paths `p n` converge in mean to `q`, and
numbers `m n` converge to `c`, then `∫ (p n - m n)²` converges to `∫ (q - c)²`. -/
theorem IsMonotonePath.tendsto_integral_sq_sub {T : ℝ} {q : ℝ → ℝ} (hq : IsMonotonePath T q)
    {p : ℕ → ℝ → ℝ} (hp : ∀ n, IsMonotonePath T (p n)) {m : ℕ → ℝ} (hmc : Tendsto m atTop (𝓝 c))
    (h : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |p n u - q u|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, (p n u - m n) ^ 2) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, (q u - c) ^ 2)) := by
  have h0 : IsMonotonePath T fun _ => (0 : ℝ) :=
    ⟨monotoneOn_const, fun _ _ => ⟨le_rfl, hq.nonneg_total⟩⟩
  have h1 := tendsto_integral_sub_sq_of_isMonotonePath h0 hq (fun _ => h0) hp (by simp) h
  have h2 := hq.tendsto_integral hp h
  have e {g : ℝ → ℝ} (hg : IsMonotonePath T g) (a : ℝ) : ∫ u in (0 : ℝ)..1, (g u - a) ^ 2 =
      (∫ u in (0 : ℝ)..1, (g u - 0) ^ 2) - 2 * a * (∫ u in (0 : ℝ)..1, g u) + a ^ 2 := by
    have i1 := hg.intervalIntegrable_sq_sub 0
    have i2 := hg.intervalIntegrable.const_mul (2 * a)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2]
    rw [show a ^ 2 = ∫ _ in (0 : ℝ)..1, a ^ 2 by simp,
      ← intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [e hq]
  exact (((h1.sub ((hmc.const_mul 2).mul h2)).add (hmc.pow 2)).congr fun n => (e (hp n) _).symm)

/-- **Growth of the variational functional: from step paths to monotone paths.** Let `f(G)` and
`exp f(G)` be integrable, and let `F` and `A` be continuous. If the functional at every step path
`p` is at least `A m + κ ∫ (p - F m)²`, where `m` is the mean of `p`, then the same bound
holds at every monotone path. The function `F` is constant for the distance to a fixed constant
path, and it is the identity for the variance of the path. -/
theorem IsMonotonePath.coe_add_mul_integral_sq_sub_le_of_forall_isStepPath (hf : Measurable f)
    (hfi : Integrable f (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) {A F : ℝ → ℝ}
    (hA : Continuous A) (hF : Continuous F) {κ : ℝ}
    (h : ∀ (k : ℕ) (ζ p : ℕ → ℝ), IsStepPath k ζ p → p k ≤ 1 →
      ((A (∫ v in (0 : ℝ)..1, stepPath k ζ p v) + κ * ∫ u in (0 : ℝ)..1,
        (stepPath k ζ p u - F (∫ v in (0 : ℝ)..1, stepPath k ζ p v)) ^ 2 : ℝ) : EReal) ≤
          ((α * stepPathRecursion f 1 k ζ p : ℝ) : EReal) + isingEntropy (stepPath k ζ p))
    {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) :
    ((A (∫ v in (0 : ℝ)..1, q v) +
      κ * ∫ u in (0 : ℝ)..1, (q u - F (∫ v in (0 : ℝ)..1, q v)) ^ 2 : ℝ) : EReal) ≤
      ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q := by
  rcases eq_top_or_lt_top (isingEntropy q) with ht | ht
  · rw [ht, EReal.coe_add_top]
    exact le_top
  lift isingEntropy q to ℝ using
    ⟨ht.ne, (EReal.bot_lt_zero.trans_le (isingEntropy_nonneg _)).ne'⟩ with s hs
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := hq.exists_seq_isStepPath
  have hp := fun n => (hr n).1.isMonotonePath (hr n).2.1
  have hm := hq.tendsto_integral hp hlr
  have hsq := hq.tendsto_integral_sq_sub hp ((hF.tendsto _).comp hm) hlr
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  refine le_of_tendsto_of_tendsto' (((hA.tendsto _).comp hm).add (hsq.const_mul _))
    (((tendsto_stepPathRecursion_monotonePathRecursion_of_integrable hf (by simpa using hfi)
      (by simpa using hfe) hq (fun n => (hr n).1) (fun n => (hr n).2.1) hlr).const_mul
        α).add_const s) fun n => ?_
  rw [← EReal.coe_le_coe_iff, EReal.coe_add (α * _), hs]
  exact (h _ _ _ (hr n).1 (hr n).2.1).trans (add_le_add_right
    (isingEntropy_mono (hr n).1.monotone_stepPath.intervalIntegrable hq.intervalIntegrable
      (hr n).2.2) _)

/-- A monotone path with vanishing second moment of the distance to `c` is almost everywhere equal
to `c`. -/
theorem ae_eq_of_integral_sq_sub_nonpos {q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (h : ∫ u in (0 : ℝ)..1, (q u - c) ^ 2 ≤ 0) : ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = c := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  exact (integral_sub_sq_nonpos_iff ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (hq.intervalIntegrable_sq_sub c))).1 h

/-- **The variational functional at a path that is almost everywhere constant.** The constant is in
`[0, 1]`, and both terms are the terms of the constant path. -/
theorem IsMonotonePath.mem_Icc_and_eq_const_of_ae_eq (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (h : ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = c) :
    c ∈ Icc (0 : ℝ) 1 ∧
      monotonePathRecursion f 1 q = stepPathRecursion f 1 1 (fun p => p) κ[c] ∧
      isingEntropy q = isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  have : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hc : c ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨u, hu, hu'⟩ := (h.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact hu ▸ hq.mem_Icc u hu'
  have hp := isStepPath_const hc.1
  have hp1 : (if 1 = 0 then 0 else c) ≤ 1 := by simpa using hc.2
  have hae : q =ᵐ[volume.restrict (Ioo 0 1)] stepPath 1 (fun p => p) κ[c] := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with u hu hu'
    rw [hu, stepPath_const c hu'.1.le]
  exact ⟨hc, by rw [monotonePathRecursion_congr_ae hf hO hq (hp.isMonotonePath hp1) hae,
    monotonePathRecursion_stepPath hf hO hp hp1], isingEntropy_congr_ae hae⟩

/-- **Replica symmetry of the variational formula at low density.** Let `f ≤ 0` be a measurable
function of bounded oscillation. Let `L` bound the second derivatives of all functions in the
recursion that starts from the smoothing `x ↦ log 𝔼 exp f(x + √(1/2) ξ)`, and let `-α₁ Λ` be a
lower bound of the variational value at some density `α₁ > 0`. If `α (L² + 4) (1 + 8 (Λ + 1 / α₁))`
is smaller than `1 / 4`, then there is a constant `c ∈ [0, 1 / 4]` such that the constant path `c`
attains the infimum in the variational formula. Moreover, the functional at any monotone path `q`
exceeds the variational value by at least a multiple of `∫ (q - c)²`. -/
theorem exists_const_forall_add_mul_integral_sq_sub_le (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hf0 : ∀ x, f x ≤ 0)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x, |deriv (deriv
      (parisiRecursion (fun x => Real.log (∫ ξ, Real.exp (f (x + √(1 - 1 / 2) * ξ))
        ∂gaussianReal 0 1)) r ζ δ)) x| ≤ L)
    (hα₁ : 0 < α₁) (hΛ : -(α₁ * Λ) ≤ perceptronParisiValue f α₁) (hα : 0 ≤ α)
    (hαL : α * ((L ^ 2 + 4) * (1 + 8 * (Λ + α₁⁻¹))) < 1 / 4) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 4), (perceptronParisiValue f α : EReal) =
        ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[c]) ∧
      ∀ q : ℝ → ℝ, IsMonotonePath 1 q →
        ((perceptronParisiValue f α + (1 / 4 - α * ((L ^ 2 + 4) * (1 + 8 * (Λ + α₁⁻¹)))) / 32 *
          ∫ u in (0 : ℝ)..1, (q u - c) ^ 2 : ℝ) : EReal) ≤
          ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q := by
  obtain ⟨c, hc, hP, h⟩ := exists_forall_stepPath_add_mul_integral_sq_sub_le hf hC hf0 hL hα₁ hΛ
    hα hαL
  have hi := integrable_and_integrable_exp_of_isBigO hf (isBigO_of_oscillation hC)
  exact ⟨c, hc, hP, fun q hq => hq.coe_add_mul_integral_sq_sub_le_of_forall_isStepPath hf hi.1 hi.2
    (A := fun _ => perceptronParisiValue f α) (F := fun _ => c) continuous_const continuous_const h⟩

/-- **Quadratic growth implies uniqueness:** if the functional at every monotone path `q` exceeds
the variational value by at least `κ ∫ (q - c)²`, with `κ > 0`, then every monotone path that
attains the infimum in the variational formula is almost everywhere equal to `c`. -/
theorem IsMonotonePath.ae_eq_const_of_add_mul_integral_sq_sub_le {q : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hq : IsMonotonePath 1 q)
    (h : ((perceptronParisiValue f α + κ * ∫ u in (0 : ℝ)..1, (q u - c) ^ 2 : ℝ) : EReal) ≤
      ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q)
    (hqP : ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q =
      perceptronParisiValue f α) : ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = c := by
  rw [hqP, EReal.coe_le_coe_iff] at h
  exact ae_eq_of_integral_sq_sub_nonpos hq (le_of_mul_le_mul_left (by linarith) hκ)

/-! ### Concave functions -/

/-- **The bound `L` for concave functions:** if `f` is concave, bounded above and of bounded
oscillation, then all functions in the recursion that starts from the smoothing of `f` with the
variance `1 - T` have a second derivative of absolute value at most `1 / (1 - T)`. -/
theorem abs_deriv_deriv_parisiRecursion_log_integral_exp_le_of_concaveOn {T U : ℝ}
    (hf : Measurable f) (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hU : ∀ x, f x ≤ U)
    (hfc : ConcaveOn ℝ univ f) (hT : T < 1) {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ)
    (hζ : ∀ p < r, 0 ≤ ζ p) (x : ℝ) : |deriv (deriv (parisiRecursion (fun x =>
      Real.log (∫ ξ, Real.exp (f (x + √(1 - T) * ξ)) ∂gaussianReal 0 1)) r ζ δ)) x| ≤
        1 / (1 - T) := by
  have hO := isBigO_of_oscillation hC
  have hs : √(1 - T) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  obtain ⟨h3, h5, -, D, D₂, hD, hD₂⟩ :=
    differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal hf hC hs
  have h6 := concaveOn_logMeanExp_comp_add_gaussianReal zero_le_one hfc √(1 - T)
    (fun x => integrable_comp_gaussianReal_of_isBigO hf hO x _)
    fun x => integrable_exp_mul_comp_gaussianReal_of_isBigO hf hO 1 x _
  simp only [logMeanExp_one] at h6
  refine abs_deriv_deriv_parisiRecursion_le_of_concaveOn h3 hD h5
    hD₂ h6 (fun x => ?_) δ hζ x
  have h7 := neg_one_div_sq_le_deriv_deriv_log_integral_exp_comp_add_gaussianReal hf hU hs x
  rwa [Real.sq_sqrt (by linarith)] at h7

/-- **Replica symmetry for concave functions.** Let `f ≤ 0` be concave and of bounded oscillation,
and let `f` be zero on `[τ, ∞)`. If `2 · 10⁹ (1 + τ²) α ≤ 1`, then the constant path
`c ∈ [0, 1 / 4]` attains the infimum in the variational formula, and the functional at any monotone
path `q` exceeds the variational value by at least `∫ (q - c)² / 1000`. The condition on `α` depends
on `f` only through `τ`. So the statement applies to all approximations of the hard constraint
`x ≥ τ` by concave functions. -/
theorem exists_const_forall_add_integral_sq_sub_le_of_concaveOn {τ : ℝ}
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hf0 : ∀ x, f x ≤ 0)
    (hfτ : ∀ x, τ ≤ x → f x = 0) (hfc : ConcaveOn ℝ univ f) (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 4), (perceptronParisiValue f α : EReal) =
        ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[c]) ∧
      ∀ q : ℝ → ℝ, IsMonotonePath 1 q →
        ((perceptronParisiValue f α + (∫ u in (0 : ℝ)..1, (q u - c) ^ 2) / 1000 : ℝ) : EReal) ≤
          ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q := by
  have hf : Measurable f := (continuousOn_univ.1 (hfc.continuousOn isOpen_univ)).measurable
  have hO := isBigO_of_oscillation hC
  set A := 6144 * (3 + τ ^ 2 / 2) with hA
  have hA0 : 0 < A := by positivity
  have hα₁ : 0 < (224 * A)⁻¹ := by positivity
  have hAα : A * (224 * A)⁻¹ = 1 / 224 := by field_simp
  have hΛ := neg_mul_le_perceptronParisiValue_of_nonpos hf hO hf0 hfτ hα₁.le
    (by rw [← hA, hAα]; norm_num)
  rw [← hA, mul_comm A] at hΛ
  have hα0 : 0 ≤ α * τ ^ 2 := by positivity
  have hκ : 1 / 1000 ≤ (1 / 4 - α * ((2 ^ 2 + 4) * (1 + 8 * (A + (224 * A)⁻¹⁻¹)))) / 32 := by
    rw [inv_inv, hA]
    linarith
  obtain ⟨c, hc, hP, h⟩ := exists_const_forall_add_mul_integral_sq_sub_le hf hC hf0 (L := 2)
    (fun r ζ δ hζ x => (abs_deriv_deriv_parisiRecursion_log_integral_exp_le_of_concaveOn hf hC hf0
      hfc (by norm_num) δ (fun p hp => (hζ p hp).1) x).trans_eq (by norm_num))
    hα₁ hΛ hα (by linarith)
  refine ⟨c, hc, hP, fun q hq => (EReal.coe_le_coe_iff.2 ?_).trans (h q hq)⟩
  have h1 := mul_le_mul_of_nonneg_right hκ
      (intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    fun u _ => sq_nonneg (q u - c))
  linarith

/-! ### Bounded functions -/

/-- A real constant cancels in an inequality in `[-∞, ∞]`. -/
private theorem coe_le_coe_add_of_add_const {a b d : ℝ} {S : EReal}
    (h : ((a + d : ℝ) : EReal) ≤ ((b + d : ℝ) : EReal) + S) : (a : EReal) ≤ (b : EReal) + S := by
  have h1 := add_le_add_left h ((-d : ℝ) : EReal)
  rwa [add_right_comm, ← EReal.coe_add, ← EReal.coe_add, add_neg_cancel_right,
    add_neg_cancel_right] at h1

/-- An additive constant in the activation, for a monotone path. -/
theorem monotonePathRecursion_add_const (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (b : ℝ) {T : ℝ} {q : ℝ → ℝ} (hq : IsMonotonePath T q) :
    monotonePathRecursion (fun x => f x + b) T q = monotonePathRecursion f T q + b := by
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := hq.exists_seq_isStepPath
  have h := tendsto_stepPathRecursion_monotonePathRecursion (hf.add_const b)
    (hO.add (isBigO_one_add_abs_of_forall_abs_le fun _ => le_rfl)) hq (fun n => (hr n).1)
      (fun n => (hr n).2.1) hlr
  simp only [stepPathRecursion_add_const hf hO] at h
  exact tendsto_nhds_unique h ((tendsto_stepPathRecursion_monotonePathRecursion hf hO hq
    (fun n => (hr n).1) (fun n => (hr n).2.1) hlr).add_const b)

/-- **The bound `L` for bounded functions:** if `|f| ≤ B`, then all functions in the recursion that
starts from the smoothing of `f` with the variance `1 / 2`, with weights in `[0, 1]`, have a second
derivative of absolute value at most `2 exp (2 B)`. -/
theorem abs_deriv_deriv_parisiRecursion_log_integral_exp_le_of_abs_le {B : ℝ} (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1)
    (x : ℝ) : |deriv (deriv (parisiRecursion (fun x =>
      Real.log (∫ ξ, Real.exp (f (x + √(1 - 1 / 2) * ξ)) ∂gaussianReal 0 1)) r ζ δ)) x| ≤
        2 * Real.exp (2 * B) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hs : √(1 - 1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs2 : √(1 - 1 / 2 : ℝ) ^ 2 = 1 / 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨h3, h5, -, D, D₂, hD, hD₂⟩ :=
    differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal hf
    (abs_sub_le_mul_one_add_abs_sub_of_forall_abs_le hB) hs
  have he : 1 ≤ Real.exp (2 * B) := Real.one_le_exp (by positivity)
  refine abs_deriv_deriv_parisiRecursion_le h3 hD h5 hD₂
    (fun x => ?_) (fun x => ?_) δ hζ x
  · have h := neg_one_div_sq_le_deriv_deriv_log_integral_exp_comp_add_gaussianReal hf
      (fun x => (abs_le.1 (hB x)).2) hs x
    rw [hs2] at h
    linarith
  · have h := deriv_deriv_add_sq_deriv_log_integral_exp_comp_add_gaussianReal_le hf hB hs x
    rw [hs2] at h
    linarith

/-- **Replica symmetry for bounded measurable functions.** Let `|f| ≤ B`. If
`500 exp (10 B) α ≤ 1`, then a constant path `c ∈ [0, 1 / 4]` attains the infimum in the variational
formula, and the functional at any monotone path `q` exceeds the variational value by at least
`∫ (q - c)² / 1000`. No smoothness of `f` is needed. -/
theorem exists_const_forall_add_integral_sq_sub_le_of_abs_le {B : ℝ} (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hα : 0 ≤ α) (hαB : 500 * Real.exp (10 * B) * α ≤ 1) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 4), (perceptronParisiValue f α : EReal) =
        ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[c]) ∧
      ∀ q : ℝ → ℝ, IsMonotonePath 1 q →
        ((perceptronParisiValue f α + (∫ u in (0 : ℝ)..1, (q u - c) ^ 2) / 1000 : ℝ) : EReal) ≤
          ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hO := isBigO_one_add_abs_of_forall_abs_le hB
  have hg := hf.add_const (-B)
  have hgB (x : ℝ) : |f x + -B| ≤ 2 * B := by
    linarith [abs_add_le (f x) (-B), hB x, abs_neg B, abs_of_nonneg hB0]
  have hκ : 1 / 1000 ≤ (1 / 4 - α * (((2 * Real.exp (2 * (2 * B))) ^ 2 + 4) *
      (1 + 8 * (2 * B + 1⁻¹)))) / 32 := by
    have h1 : 1 + 8 * (2 * B + 1⁻¹) ≤ 9 * Real.exp (2 * B) := by
      linarith [Real.add_one_le_exp (2 * B)]
    have h2 : (2 * Real.exp (2 * (2 * B))) ^ 2 + 4 ≤ 8 * Real.exp (8 * B) := by
      have e : (2 * Real.exp (2 * (2 * B))) ^ 2 = 4 * Real.exp (8 * B) := by
        rw [mul_pow, ← Real.exp_nsmul, nsmul_eq_mul]
        norm_num
        ring_nf
      linarith [Real.one_le_exp (show 0 ≤ 8 * B by positivity)]
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (by positivity) (by positivity)) hα
    have e : Real.exp (10 * B) = Real.exp (8 * B) * Real.exp (2 * B) := by
      rw [← Real.exp_add]; ring_nf
    rw [e] at hαB
    linarith
  obtain ⟨c, hc, hP, h⟩ := exists_const_forall_add_mul_integral_sq_sub_le (α₁ := 1) (Λ := 2 * B) hg
    (abs_sub_le_mul_one_add_abs_sub_of_forall_abs_le hgB)
    (fun x => by linarith [(abs_le.1 (hB x)).2])
    (fun r ζ δ hζ x => abs_deriv_deriv_parisiRecursion_log_integral_exp_le_of_abs_le hg hgB δ hζ x)
    one_pos (neg_mul_le_perceptronParisiValue hg hgB zero_le_one) hα (by linarith)
  rw [perceptronParisiValue_add_const hf hO _ hα] at hP h
  refine ⟨c, hc, ?_, fun q hq => ?_⟩
  · rw [stepPathRecursion_add_const hf hO, mul_add] at hP
    refine (perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hf hO hα
      (isStepPath_const hc.1) (by simpa using hc.2.trans (by norm_num))).antisymm ?_
    have h1 := congrArg (· + ((-(α * -B) : ℝ) : EReal)) hP
    simp only [add_right_comm _ (isingEntropy _), ← EReal.coe_add, add_neg_cancel_right] at h1
    exact h1.ge
  · have h1 := h q hq
    rw [monotonePathRecursion_add_const hf hO _ hq, mul_add α _ (-B), add_right_comm] at h1
    refine (EReal.coe_le_coe_iff.2 ?_).trans (coe_le_coe_add_of_add_const (d := α * -B) h1)
    have h2 := mul_le_mul_of_nonneg_right hκ (intervalIntegral.integral_nonneg (μ := volume)
      zero_le_one fun u _ => sq_nonneg (q u - c))
    linarith

end SpinGlasses
