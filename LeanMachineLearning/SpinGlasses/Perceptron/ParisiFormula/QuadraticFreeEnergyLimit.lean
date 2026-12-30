/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticPathValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestrictedBoltzmannMachine
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfield
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableActivation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticMinimizerUniqueness
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation

/-!
# The Hopfield model with Gaussian patterns at every temperature

The Hopfield model with standard Gaussian patterns and the inverse temperature `b` is the Ising
perceptron with the activation `f y = b y² / 2`. For `b ≥ 1` the function `exp f` is not integrable
for the Gaussian law, so the theorems for integrable activations do not apply. This file proves the
limit of the free energy per spin for all `b ≥ 0`, if the number of patterns `M N` satisfies
`M N / N → α` with `α > 0`. The limit is the minimum of

`α W(q) + S(q)`, with `W(q) = (b / 2) ∫ 1 / D(t) dt` and `D(t) = 1 - b ∫ (1 - max (q u) t) du`,

over the monotone paths `q : (0, 1) → [0, 1]` with `D 0 > 0`, where `S` is the Ising entropy. The
condition `D 0 > 0` is `b (1 - ∫ q) < 1`. It holds for every path if `b < 1`. The minimum is
attained at one path only, up to null sets.

The proof replaces `f` by `min f (n + 1)`. The error per spin is `O(1 / n)`, uniformly in `N`, by
`SpinGlasses.integrable_and_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_le`. The Parisi
formula holds for the bounded functions, and their variational values increase to the minimum
above, because the values of the recursion tend to infinity at the paths with `D 0 ≤ 0`.

The condition `α > 0` is needed. For `α = 0` and `b > 1` the limit is not determined by `α`: it is
`0` without patterns, and for one pattern it is positive.

For patterns of random signs the limit is the same for all `b ≤ 1`, see
`SubGaussianEndpoint.lean`. For `b > 1` and small `α` it is a different number, see
`HopfieldSignPatternGap.lean`.

## Main results

* `SpinGlasses.exists_quadraticPathValue_add_isingEntropy_eq`: the minimum is attained, at one path
  only.
* `SpinGlasses.tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_isMinimizer`,
  `SpinGlasses.tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_isMinimizer`: the limit of the
  free energy per spin, in `L¹` and in mean.
* `SpinGlasses.perceptronParisiValue_half_mul_sq_eq_of_isMinimizer`: for `b < 1` the minimum is the
  variational value of the perceptron with the activation `b y² / 2`.
* `SpinGlasses.tendsto_integral_abs_bipartiteFreeEnergy_gaussianReal_of_isMinimizer`: the same limit
  for restricted Boltzmann machines with Gaussian hidden units and any strength of the couplings.

## References

* F. Camilli, P. Contucci, E. Mingione, *The solution of the Hopfield model with Gaussian patterns*,
  2026, arXiv:2610.32618. Equation (3) there is a different formula for the limit, for all `b > 0`.
* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, equation (1.15): the limit for Gaussian patterns as a
  supremum of minima over paths.

No source was found for the formula in this file.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open TauCeti.Probability (rademacherMeasure)

namespace SpinGlasses

open scoped IsingPerturbation

variable {b α β P : ℝ} {g : ℕ → ℝ → ℝ} {C : ℕ → ℝ}

/-! ### The variational problem -/

/-- There is a constant path with a positive denominator and a finite entropy. -/
private theorem exists_quadraticPathDenom_pos_isingEntropy_eq (hb : 0 ≤ b) :
    ∃ (q : ℝ → ℝ) (s : ℝ), IsMonotonePath 1 q ∧ 0 < quadraticPathDenom b q 0 ∧
      isingEntropy q = s := by
  have hc : b / (b + 1) ∈ Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  obtain ⟨r, hr, hrc⟩ := exists_integral_tanh_sq_sqrt_eq hc
  have hq : IsMonotonePath 1 fun _ : ℝ => b / (b + 1) := .const ⟨hc.1, hc.2.le⟩
  refine ⟨_, _, hq, ?_, isingEntropy_const_eq (hc.1.trans hr) hrc⟩
  have : b * (1 - b / (b + 1)) = b / (b + 1) := by
    field_simp
    ring
  rw [hq.quadraticPathDenom_zero]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, this]
  exact sub_pos.2 hc.2

/-- The limit of the minimizers for the functions `g n` is a path with a positive denominator, and
the functional at this path is at most the limit `P` of the variational values. -/
private theorem exists_quadraticPathValue_add_isingEntropy_le (hb : 0 ≤ b) (hα : 0 < α)
    (hg : ∀ n, Measurable (g n)) (hg0 : ∀ n y, 0 ≤ g n y) (hgb : ∀ n y, g n y ≤ b / 2 * y ^ 2)
    (hgC : ∀ n y, g n y ≤ C n) (hgt : ∀ y, Tendsto (g · y) atTop (𝓝 (b / 2 * y ^ 2)))
    (hgm : ∀ y, Monotone (g · y))
    (hP : Tendsto (fun n => perceptronParisiValue (g n) α) atTop (𝓝 P)) :
    ∃ q, IsMonotonePath 1 q ∧ 0 < quadraticPathDenom b q 0 ∧
      ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q ≤ P := by
  have hgO (n : ℕ) : g n =O[⊤] fun x => 1 + |x| := isBigO_one_add_abs_of_forall_abs_le
    fun y => (abs_of_nonneg (hg0 n y)).trans_le (hgC n y)
  choose p hp hpe using fun n => exists_isMonotonePath_eq_perceptronParisiValue (hg n) (hgO n) hα.le
  obtain ⟨φ, q, hφ, hq, hlim⟩ := exists_subseq_isMonotonePath_tendsto hp
  -- the limit path satisfies the bound for every fixed truncation
  have hJ (J : ℕ) : ((α * monotonePathRecursion (g J) 1 q : ℝ) : EReal) + isingEntropy q ≤ P := by
    refine ((isPathContinuous_monotonePathRecursion (hg J) (hgO J) 1).const_mul α
      ).add_isingEntropy_le_of_ae_tendsto (fun n => hp (φ n)) hq
      ((ae_restrict_mem measurableSet_Ioo).mono hlim) (hP.comp hφ.tendsto_atTop) ?_
    filter_upwards [eventually_ge_atTop J] with n hn
    have h1 := integrable_mul_and_integrable_exp_of_isBigO (hg J) (hgO J) √1
    have h2 := integrable_mul_and_integrable_exp_of_isBigO (hg (φ n)) (hgO (φ n)) √1
    refine (add_le_add_left (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left ?_ hα.le)) _).trans
      (hpe (φ n)).le
    exact monotonePathRecursion_le_monotonePathRecursion_of_integrable (hg J) (hg _)
      (fun y => hgm y (hn.trans (hφ.id_le n))) h1.1 h1.2 h2.1 h2.2 (hp (φ n))
  have hJ' (J : ℕ) : monotonePathRecursion (g J) 1 q ≤ P / α := by
    rw [le_div_iff₀' hα, ← EReal.coe_le_coe_iff]
    exact (le_add_of_nonneg_right (isingEntropy_nonneg q)).trans (hJ J)
  have h0 : 0 < quadraticPathDenom b q 0 := by
    by_contra h
    obtain ⟨n, hn⟩ := ((hq.tendsto_monotonePathRecursion_half_mul_sq_atTop hb hg hg0 hgb hgC hgt
      (not_lt.1 h)).eventually_gt_atTop (P / α)).exists
    exact absurd (hJ' n) (not_le.2 hn)
  refine ⟨q, hq, h0, ?_⟩
  have hV := ((hq.tendsto_monotonePathRecursion_half_mul_sq hb hg hg0 hgb hgC hgt h0).2.const_mul α)
  have h1 : isingEntropy q ≤ ((P - α * quadraticPathValue b q : ℝ) : EReal) :=
    ge_of_tendsto' ((continuous_coe_real_ereal.tendsto _).comp (tendsto_const_nhds.sub hV))
      fun J => by
      simp only [Function.comp_apply]
      rw [EReal.coe_sub]
      exact EReal.le_sub_iff_add_le (by simp) (by simp) |>.2 (by rw [add_comm]; exact hJ J)
  refine (add_le_add_right h1 _).trans_eq ?_
  rw [← EReal.coe_add, add_sub_cancel]

/-- **The variational values of bounded approximations of** `b y² / 2` **converge to a minimum over
the monotone paths with a positive denominator.** The functions `g n` are nonnegative, bounded and
increasing in `n`, and they converge pointwise to `b y² / 2`. -/
private theorem exists_tendsto_perceptronParisiValue_half_mul_sq (hb : 0 ≤ b) (hα : 0 < α)
    (hg : ∀ n, Measurable (g n)) (hg0 : ∀ n y, 0 ≤ g n y) (hgb : ∀ n y, g n y ≤ b / 2 * y ^ 2)
    (hgC : ∀ n y, g n y ≤ C n) (hgt : ∀ y, Tendsto (g · y) atTop (𝓝 (b / 2 * y ^ 2)))
    (hgm : ∀ y, Monotone (g · y)) :
    ∃ P : ℝ, Tendsto (fun n => perceptronParisiValue (g n) α) atTop (𝓝 P) ∧
      (∃ q, IsMonotonePath 1 q ∧ 0 < quadraticPathDenom b q 0 ∧
        ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P) ∧
      ∀ q, IsMonotonePath 1 q → 0 < quadraticPathDenom b q 0 →
        (P : EReal) ≤ ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q := by
  have hgO (n : ℕ) : g n =O[⊤] fun x => 1 + |x| := isBigO_one_add_abs_of_forall_abs_le
    fun y => (abs_of_nonneg (hg0 n y)).trans_le (hgC n y)
  have hmono : Monotone fun n => perceptronParisiValue (g n) α := fun n m hnm => by
    obtain ⟨h1, h2⟩ := integrable_and_integrable_exp_of_isBigO (hg n) (hgO n)
    obtain ⟨h3, h4⟩ := integrable_and_integrable_exp_of_isBigO (hg m) (hgO m)
    exact perceptronParisiValue_mono_of_integrable (hg n) h1 h2 (hg m) h3 h4 hα.le
      fun y => hgm y hnm
  have hup {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0) (n : ℕ) :
      (perceptronParisiValue (g n) α : EReal) ≤
        ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q :=
    (perceptronParisiValue_le_add_isingEntropy (hg n) (hgO n) hα.le hq).trans (add_le_add_left
      (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left
        ((hq.tendsto_monotonePathRecursion_half_mul_sq hb hg hg0 hgb hgC hgt h0).1 n) hα.le)) _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ n, perceptronParisiValue (g n) α ≤ A := by
    obtain ⟨q, s, hq, h0, hs⟩ := exists_quadraticPathDenom_pos_isingEntropy_eq hb
    refine ⟨α * quadraticPathValue b q + s, fun n => ?_⟩
    have h := hup hq h0 n
    rwa [hs, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  obtain ⟨P, hP⟩ : ∃ P, Tendsto (fun n => perceptronParisiValue (g n) α) atTop (𝓝 P) :=
    ⟨_, tendsto_atTop_ciSup hmono ⟨A, forall_mem_range.2 hA⟩⟩
  obtain ⟨q, hq, h0, hle⟩ :=
    exists_quadraticPathValue_add_isingEntropy_le hb hα hg hg0 hgb hgC hgt hgm hP
  have hPle {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0) :
      (P : EReal) ≤ ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q :=
    le_of_tendsto' ((continuous_coe_real_ereal.tendsto _).comp hP) (hup hq h0)
  exact ⟨P, hP, ⟨q, hq, h0, hle.antisymm (hPle hq h0)⟩, fun q hq h0 => hPle hq h0⟩

/-! ### The free energy -/

/-- The bound of the error of the truncation converges if `M N / N → α > 0`. -/
private theorem tendsto_truncation_error {M : ℕ → ℕ} (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (49152 * (4 + (1 + 2 * ((N : ℝ) + M N)) ^ 2) /
      (M N + 2))) atTop (𝓝 (49152 * (4 * (1 + α) ^ 2) / α)) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h3 : Tendsto (fun N : ℕ => 49152 * (4 * (N : ℝ)⁻¹ ^ 2 +
      ((N : ℝ)⁻¹ + 2 * (1 + (M N : ℝ) / N)) ^ 2) / ((M N : ℝ) / N + 2 * (N : ℝ)⁻¹)) atTop
        (𝓝 (49152 * (4 * 0 ^ 2 + (0 + 2 * (1 + α)) ^ 2) / (α + 2 * 0))) :=
    ((((hN.pow 2).const_mul 4).add ((hN.add ((hM.const_add 1).const_mul 2)).pow 2)).const_mul
      49152).div (hM.add (hN.const_mul 2)) (by simpa using hα.ne')
  refine (h3.congr' ?_).trans_eq (by congr 1; ring)
  filter_upwards [eventually_gt_atTop 0] with N hN0
  have : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  field_simp

/-- The function `min (b y² / 2) (n + 1)` is at least `b y² / 2 - b² y⁴ / (16 (n + 1))`. -/
private theorem half_mul_sq_sub_le_min (n : ℕ) (y : ℝ) :
    b / 2 * y ^ 2 - b ^ 2 / (16 * ((n : ℝ) + 1)) * y ^ 4 ≤
      min (b / 2 * y ^ 2) ((n : ℝ) + 1) := by
  refine le_min (sub_le_self _ (by positivity)) ?_
  have h : 0 ≤ (b * y ^ 2 - 4 * ((n : ℝ) + 1)) ^ 2 / (16 * ((n : ℝ) + 1)) := by positivity
  have e : (b * y ^ 2 - 4 * ((n : ℝ) + 1)) ^ 2 / (16 * ((n : ℝ) + 1)) =
      b ^ 2 / (16 * ((n : ℝ) + 1)) * y ^ 4 - b / 2 * y ^ 2 + ((n : ℝ) + 1) := by
    field_simp
    ring
  linarith

/-- The minimum is attained, and the free energy per spin converges to it in `L¹`. -/
private theorem exists_tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq (hb : 0 ≤ b)
    (hα : 0 < α) :
    ∃ P : ℝ, (∃ q, IsMonotonePath 1 q ∧ 0 < quadraticPathDenom b q 0 ∧
        ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P) ∧
      (∀ q, IsMonotonePath 1 q → 0 < quadraticPathDenom b q 0 →
        (P : EReal) ≤ ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q) ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - P|
          ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  let g : ℕ → ℝ → ℝ := fun n y => min (b / 2 * y ^ 2) (n + 1)
  have hg (n) : Measurable (g n) := by fun_prop
  have hf0 (y : ℝ) : 0 ≤ b / 2 * y ^ 2 := by positivity
  have hg0 (n y) : 0 ≤ g n y := le_min (hf0 y) (by positivity)
  have hgb (n y) : g n y ≤ b / 2 * y ^ 2 := min_le_left _ _
  have hgC (n y) : g n y ≤ n + 1 := min_le_right _ _
  have hgt (y : ℝ) : Tendsto (g · y) atTop (𝓝 (b / 2 * y ^ 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈b / 2 * y ^ 2⌉₊] with n hn
    exact (min_eq_left ((Nat.ceil_le.1 hn).trans (le_add_of_nonneg_right zero_le_one))).symm
  have hgm (y : ℝ) : Monotone (g · y) := fun n m hnm =>
    min_le_min_left _ (by gcongr)
  obtain ⟨P, hP, h1, h2⟩ :=
    exists_tendsto_perceptronParisiValue_half_mul_sq hb hα hg hg0 hgb hgC hgt hgm
  refine ⟨P, h1, h2, fun M hM => ?_⟩
  have hR := tendsto_truncation_error hα hM
  set R := 49152 * (4 * (1 + α) ^ 2) / α with hRdef
  have hR0 : 0 ≤ R := by positivity
  refine tendsto_integral_norm_sub_of_forall_exists (E := ℝ)
    (P := fun N : ℕ => patternLaw[M N, N]) fun ε hε => ?_
  have hn : Tendsto (fun n : ℕ => b ^ 2 / (16 * ((n : ℝ) + 1)) * (R + 1)) atTop (𝓝 0) := by
    have h3 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul (b ^ 2 / 16 * (R + 1))
    refine (h3.congr fun n => ?_).trans_eq (by simp)
    field_simp
  have hP' := (hP.sub_const P).abs
  rw [sub_self, abs_zero] at hP'
  obtain ⟨n, hn, hPn⟩ := ((hn.eventually_le_const hε).and (hP'.eventually_le_const hε)).exists
  have hi : Integrable (g n) (gaussianReal 0 1) :=
    .of_bound (hg n).aestronglyMeasurable (n + 1) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (hg0 n y)]
      exact hgC n y)
  have he : Integrable (fun y => Real.exp (g n y)) (gaussianReal 0 1) :=
    .of_bound (hg n).exp.aestronglyMeasurable (Real.exp (n + 1)) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (hgC n y))
  refine ⟨_, _, hPn, tendsto_integral_abs_perceptronFreeEnergy_sub_of_integrable (hg n) hi he hM,
    ?_⟩
  filter_upwards [hR.eventually_lt_const (lt_add_one R), eventually_ne_atTop 0] with N h4 hN
  obtain ⟨h5, h6⟩ := integrable_and_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_le
    (N := N) (M := M N) (by positivity) (hg n) (hgb n)
    (half_mul_sq_sub_le_min n)
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 N.cast_nonneg
  simp only [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg hN0, integral_const_mul]
  refine ⟨(integrable_perceptronFreeEnergy_of_integrable hi _ _).const_mul _,
    h5.const_mul _, ?_⟩
  calc _ ≤ (N : ℝ)⁻¹ * (b ^ 2 / (16 * ((n : ℝ) + 1)) * _) := mul_le_mul_of_nonneg_left h6 hN0
    _ = b ^ 2 / (16 * ((n : ℝ) + 1)) * ((N : ℝ)⁻¹ * _) := mul_left_comm _ _ _
    _ ≤ b ^ 2 / (16 * ((n : ℝ) + 1)) * (R + 1) :=
      mul_le_mul_of_nonneg_left h4.le (by positivity)
    _ ≤ ε := hn

/-- **The variational problem of the Hopfield model with Gaussian patterns.** Let `b ≥ 0` and
`α > 0`. Over the monotone paths `q` with `quadraticPathDenom b q 0 > 0`, the sum of
`α quadraticPathValue b q` and of the Ising entropy has a finite minimum. It is attained, and two
minimizers are equal almost everywhere. -/
theorem exists_quadraticPathValue_add_isingEntropy_eq (hb : 0 ≤ b) (hα : 0 < α) :
    ∃ (P : ℝ) (q : ℝ → ℝ), IsMonotonePath 1 q ∧ 0 < quadraticPathDenom b q 0 ∧
      ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P ∧
      ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
        (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p ∧
        (((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p = P →
          p =ᵐ[volume.restrict (Ioo 0 1)] q) := by
  obtain ⟨P, ⟨q, hq, h0, h⟩, hP, -⟩ :=
    exists_tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq hb hα
  exact ⟨P, q, hq, h0, h, fun p hp hp0 => ⟨hP p hp hp0, fun hpP =>
    ae_eq_of_quadraticPathValue_add_isingEntropy_le hb hα hP hp hq hp0 h0 hpP.le h.le⟩⟩

section IsMinimizer

variable {q : ℝ → ℝ} {M : ℕ → ℕ}

/-- **The free energy of the Hopfield model with Gaussian patterns, at every temperature.** Let
`b ≥ 0` be the inverse temperature, and let `M N / N → α` with `α > 0`. Let `P` be the minimum of
`α quadraticPathValue b q` plus the Ising entropy over the monotone paths `q` with
`quadraticPathDenom b q 0 > 0`. Then the free energy per spin converges to `P` in `L¹`. The free
energy is integrable by `integrable_perceptronFreeEnergy_half_mul_sq`. -/
theorem tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_isMinimizer (hb : 0 ≤ b)
    (hα : 0 < α) (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0)
    (hqP : ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - P|
      ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨P', ⟨p, hp, hp0, hpP⟩, hP', h⟩ :=
    exists_tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq hb hα
  have e : P = P' := EReal.coe_injective
    (((hP p hp hp0).trans_eq hpP).antisymm ((hP' q hq h0).trans_eq hqP))
  exact e ▸ h M hM

/-- **The mean free energy per spin of the Hopfield model with Gaussian patterns** converges to the
minimum `P` of `tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_isMinimizer`, for all
`b ≥ 0` and `α > 0`. -/
theorem tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_isMinimizer (hb : 0 ≤ b)
    (hα : 0 < α) (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0)
    (hqP : ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂patternLaw[M N, N]) atTop (𝓝 P) := by
  simp only [← integral_const_mul]
  exact tendsto_integral_of_tendsto_integral_norm_sub
    (.of_forall fun N => (integrable_perceptronFreeEnergy_half_mul_sq b).const_mul _)
    (tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_isMinimizer hb hα hq h0 hqP hP hM)

/-- **The two variational formulas agree for** `b < 1`: the minimum `P` is the variational value of
the Ising perceptron with the activation `b y² / 2`, because both are the limit of the free energy
per spin. -/
theorem perceptronParisiValue_half_mul_sq_eq_of_isMinimizer (hb : 0 ≤ b) (hb1 : b < 1)
    (hα : 0 < α) (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0)
    (hqP : ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p) :
    perceptronParisiValue (fun y => b / 2 * y ^ 2) α = P := by
  have hM := tendsto_natFloor_mul_natCast_div hα.le
  exact tendsto_nhds_unique (tendsto_integral_perceptronFreeEnergy_half_mul_sq hb1 hM)
    (tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_isMinimizer hb hα hq h0 hqP hP hM)

/-- **Restricted Boltzmann machines with Gaussian hidden units, for couplings of any strength.** Let
the visible units be uniform signs, let the hidden units be standard Gaussian variables, and let the
couplings be `β N^{-1/2} x a i` with independent standard Gaussian entries `x a i`. Let
`M N / N → α` with `α > 0`. Then the free energy per visible unit converges in `L¹` to the
minimum `P` for `b = β²`. -/
theorem tendsto_integral_abs_bipartiteFreeEnergy_gaussianReal_of_isMinimizer
    (hα : 0 < α) (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom (β ^ 2) q 0)
    (hqP : ((α * quadraticPathValue (β ^ 2) q : ℝ) : EReal) + isingEntropy q = P)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom (β ^ 2) p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue (β ^ 2) p : ℝ) : EReal) + isingEntropy p)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * bipartiteFreeEnergy (fun _ => rademacherMeasure)
      (fun _ => gaussianReal 0 1) ((β / √N) • Matrix.of x) - P| ∂patternLaw[M N, N]) atTop
        (𝓝 0) := by
  simp only [bipartiteFreeEnergy_rademacherMeasure_gaussianReal]
  exact tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_isMinimizer (sq_nonneg β) hα hq h0
    hqP hP hM

end IsMinimizer

end SpinGlasses
