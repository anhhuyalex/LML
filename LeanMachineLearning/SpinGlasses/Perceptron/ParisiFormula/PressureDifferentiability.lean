/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.Analysis.Convex.LipschitzSmooth
import LeanMachineLearning.ForMathlib.Analysis.Convex.SecondDifference
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.Probability.UniformOn
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionMixture
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import TauCeti.Analysis.Optimization.LipschitzSmooth
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathApproximation
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The limiting pressure of the Ising perceptron is differentiable in the activation

Let `𝒫(f)` be the variational value of the Ising perceptron at a fixed density `α ≥ 0`, as a
function of the activation `f`. It is convex, as the limit of the convex functions
`f ↦ N⁻¹ 𝔼 log 2^{-N} ∑ exp (∑ f (fields))`. It also satisfies a bound in the other direction: for
a probability measure `ν` on a finite set of indices,

`∫ 𝒫(f i) dν(i) ≤ 𝒫(log ∫ exp (f i) dν(i))`,

so that `φ ↦ 𝒫(log φ)` is concave. This holds for the recursion of every step path, and is preserved
by the infimum over the paths. For the two functions `f + g` and `f - g` it gives

`0 ≤ 𝒫(f + g) + 𝒫(f - g) - 2 𝒫(f) ≤ 2 (𝒫(f + log cosh g) - 𝒫(f))`.

So the second differences are small, and `𝒫` is differentiable in every direction of linear growth
at every activation of linear growth. For bounded directions it is Fréchet differentiable, and the
derivative is Lipschitz. The argument uses neither a minimizing path nor the derivative of the
recursion.

## Main results

* `SpinGlasses.convexOn_perceptronParisiValue`: convexity in the activation.
* `SpinGlasses.integral_perceptronParisiValue_le`: the bound for mixtures.
* `SpinGlasses.differentiable_perceptronParisiValue_add_smul`: differentiability along lines.
* `SpinGlasses.lipschitzSmoothWith_perceptronParisiValue_add_linearMap`: a Lipschitz derivative for
  bounded directions that depend linearly on a point of a normed space. The supremum norm
  (`SpinGlasses.lipschitzSmoothWith_perceptronParisiValue_boundedContinuousFunction`) and finitely
  many directions (`SpinGlasses.lipschitzSmoothWith_perceptronParisiValue_add_sum`) are special
  cases.

## References

* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Proposition 7.1, for
  finitely many bounded Lipschitz directions.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped BoundedContinuousFunction NNReal

namespace SpinGlasses

variable {f g : ℝ → ℝ} {α : ℝ} {N M : ℕ}

/-! ### The free energy as a function of the activation -/

/-- The free energy of a general energy as the logarithm of a mean over the uniform law on
`{-1, 1}^N`. -/
theorem isingPatternFreeEnergy_eq_log_integral_uniformOn {𝒳 : Type*} (U : (Fin N → ℤˣ) → 𝒳 → ℝ)
    (x : Fin M → 𝒳) : isingPatternFreeEnergy U x =
      Real.log (∫ σ, Real.exp (∑ a, U σ (x a)) ∂uniformOn (univ : Set (Fin N → ℤˣ))) := by
  rw [TauCeti.Probability.integral_uniformOn_univ, isingPatternFreeEnergy_def]
  simp

/-- The free energy is the logarithm of a mean over uniformly distributed spins. -/
theorem perceptronFreeEnergy_eq_log_integral_uniformOn (f : ℝ → ℝ) (x : Fin M → Fin N → ℝ) :
    perceptronFreeEnergy f x = Real.log (∫ σ, Real.exp (∑ a, f patternField[N, σ, x a])
      ∂uniformOn (univ : Set (Fin N → ℤˣ))) := by
  rw [perceptronFreeEnergy_eq_isingPatternFreeEnergy,
    isingPatternFreeEnergy_eq_log_integral_uniformOn]

/-- The free energy is convex in the activation, for fixed patterns. -/
theorem convexOn_perceptronFreeEnergy (x : Fin M → Fin N → ℝ) :
    ConvexOn ℝ univ fun f : ℝ → ℝ => perceptronFreeEnergy f x := by
  simp only [perceptronFreeEnergy_eq_log_integral_uniformOn]
  refine convexOn_log_integral_exp convex_univ (fun σ => ⟨convex_univ, ?_⟩)
    fun _ _ => .of_finite
  intro f _ g _ a b _ _ _
  simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- The free energy is nondecreasing in the activation, for fixed patterns. -/
theorem perceptronFreeEnergy_mono (x : Fin M → Fin N → ℝ) :
    Monotone fun f : ℝ → ℝ => perceptronFreeEnergy f x := fun f g h => by
  simp only [perceptronFreeEnergy_eq_isingPatternFreeEnergy]
  exact isingPatternFreeEnergy_mono fun _ _ => h _

/-! ### The variational value as a function of the activation -/

/-- **The variational value is convex in the activation,** as a limit of convex functions. -/
theorem convexOn_perceptronParisiValue (hα : 0 ≤ α) :
    ConvexOn ℝ (measurableLinearGrowth : Set (ℝ → ℝ)) fun f => perceptronParisiValue f α := by
  have hM : Tendsto (fun N : ℕ => (⌊α * N⌋₊ : ℝ) / N) atTop (𝓝 α) :=
    tendsto_natFloor_mul_natCast_div hα
  have hlim := fun f (hf : f ∈ measurableLinearGrowth) =>
    tendsto_integral_perceptronFreeEnergy hf.1 hf.2 hα hM
  refine ⟨Submodule.convex _, fun f hf g hg a b ha hb hab => ?_⟩
  refine le_of_tendsto_of_tendsto (hlim _ (Submodule.convex _ hf hg ha hb hab))
    (((hlim f hf).const_smul a).add ((hlim g hg).const_smul b))
    ((eventually_ne_atTop 0).mono fun N hN => ?_)
  have hi := fun f (hf : f ∈ measurableLinearGrowth) =>
    (variance_perceptronFreeEnergy_le hN hf.1 (integrable_exp_abs_of_isBigO hf.1 hf.2)
      ⌊α * N⌋₊).1.integrable one_le_two
  have h := integral_mono (hi _ (Submodule.convex _ hf hg ha hb hab))
    (((hi f hf).const_mul a).add ((hi g hg).const_mul b)) fun x =>
      (convexOn_perceptronFreeEnergy x).2 (mem_univ f) (mem_univ g) ha hb hab
  simp only [Pi.add_apply] at h
  rw [integral_add ((hi f hf).const_mul a) ((hi g hg).const_mul b), integral_const_mul,
    integral_const_mul] at h
  simp only [smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.2 N.cast_nonneg)).trans_eq (by ring)

/-- The variational value is nondecreasing in the activation. -/
theorem perceptronParisiValue_mono (hf : f ∈ measurableLinearGrowth)
    (hg : g ∈ measurableLinearGrowth) (hα : 0 ≤ α) (h : ∀ x, f x ≤ g x) :
    perceptronParisiValue f α ≤ perceptronParisiValue g α := by
  obtain ⟨h1, h2⟩ := integrable_and_integrable_exp_of_isBigO hf.1 hf.2
  obtain ⟨h3, h4⟩ := integrable_and_integrable_exp_of_isBigO hg.1 hg.2
  simpa using perceptronParisiValue_le_add_of_integrable (ε := 0) hf.1 h1 h2 hg.1 h3 h4 hα
    fun k ζ q hq hq1 => by
      simpa using stepPathRecursion_le_stepPathRecursion_of_integrable (T := 1) hf.1 hg.1 h
        (by simpa using h1) (by simpa using h3) (by simpa using h4) hq hq1

/-- **The variational value is continuous for dominated convergence almost everywhere:** if the
measurable functions `g i` converge to `f` almost everywhere and satisfy one bound of linear growth,
then the variational values converge. -/
theorem tendsto_perceptronParisiValue {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → ℝ → ℝ} (hf : f ∈ measurableLinearGrowth) (hg : ∀ i, Measurable (g i)) {C : ℝ}
    (hgC : ∀ i x, |g i x| ≤ C * (1 + |x|)) (hα : 0 ≤ α)
    (hlim : ∀ᵐ x, Tendsto (fun i => g i x) l (𝓝 (f x))) :
    Tendsto (fun i => perceptronParisiValue (g i) α) l (𝓝 (perceptronParisiValue f α)) := by
  refine tendsto_of_seq_tendsto fun u hu => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hgO : ∀ i, g i =O[⊤] fun x => 1 + |x| := fun i =>
    isBigO_one_add_abs_of_forall_abs_le_mul (hgC i)
  filter_upwards [eventually_forall_abs_stepPathRecursion_sub_lt (ε := ε / (α + 1)) hf.1 hf.2
    (fun n => hg (u n)) (fun n => hgC (u n)) zero_le_one
    ((gaussianReal_absolutelyContinuous 0 (by simp)).ae_le
      (hlim.mono fun x hx => hx.comp hu)) (by positivity)] with n hn
  refine (abs_perceptronParisiValue_sub_le (hg _) (hgO _) hf.1 hf.2 hα fun k ζ q hq hq1 =>
    (hn k ζ q hq hq1).le).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  linarith

/-! ### Mixtures and second differences -/

section Mixture

variable {Λ : Type*} [Finite Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ] {ν : Measure Λ}
  [IsProbabilityMeasure ν] {u : Λ → ℝ → ℝ} {F : ℝ → ℝ}

/-- **The value of a step path at a mixture** `F ≥ log ∫ exp (u i) dν(i)` is at least the mean of
the values at the functions `u i`. -/
theorem integral_stepPathRecursion_le (hu : ∀ i, u i ∈ measurableLinearGrowth)
    (hF : F ∈ measurableLinearGrowth) (h : ∀ x, Real.log (∫ i, Real.exp (u i x) ∂ν) ≤ F x) {k : ℕ}
    {ζ q : ℕ → ℝ} (hq : IsStepPath k ζ q) (T : ℝ) :
    ∫ i, stepPathRecursion (u i) T k ζ q ∂ν ≤ stepPathRecursion F T k ζ q := by
  have := logMeanExp_parisiRecursion_le hu hF (t := 1) (by simpa only [logMeanExp_one] using h)
    (s := 0) (fun p => √(Function.update q (k + 1) T (p + 1) - q p))
    hq.strictMonoOn_weight_Iio.monotoneOn (fun p hp => (hq.weight_mem_Icc p hp).1)
    (fun p hp => (hq.weight_mem_Icc p hp).2) zero_le_one 0
  simpa only [logMeanExp_zero, ← stepPathRecursion_def] using this

/-- **The variational value at a mixture** `F ≥ log ∫ exp (u i) dν(i)` is at least the mean of the
values at the functions `u i`. So `φ ↦ 𝒫(log φ)` is concave. -/
theorem integral_perceptronParisiValue_le (hu : ∀ i, u i ∈ measurableLinearGrowth)
    (hF : F ∈ measurableLinearGrowth) (h : ∀ x, Real.log (∫ i, Real.exp (u i x) ∂ν) ≤ F x)
    (hα : 0 ≤ α) : ∫ i, perceptronParisiValue (u i) α ∂ν ≤ perceptronParisiValue F α := by
  rw [← EReal.coe_le_coe_iff, coe_perceptronParisiValue hF.1 hF.2 hα]
  refine le_iInf fun k => le_iInf fun ζ => le_iInf fun q => le_iInf fun hq => le_iInf fun hq1 => ?_
  have hle (i : Λ) :=
    perceptronParisiValue_le_stepPathRecursion_add_isingEntropy (hu i).1 (hu i).2 hα hq hq1
  rcases eq_or_ne (isingEntropy (stepPath k ζ q)) ⊤ with hS | hS
  · rw [hS, EReal.coe_add_top]
    exact le_top
  lift isingEntropy (stepPath k ζ q) to ℝ using
    ⟨hS, ne_bot_of_le_ne_bot EReal.zero_ne_bot (isingEntropy_nonneg _)⟩ with S
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hle ⊢
  refine (integral_mono .of_finite .of_finite hle).trans ?_
  rw [integral_add .of_finite (integrable_const S), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have := integral_stepPathRecursion_le hu hF h hq 1
  gcongr

end Mixture

/-- The function `log cosh g` has linear growth if `g` has. -/
theorem log_cosh_mem_measurableLinearGrowth (hg : g ∈ measurableLinearGrowth) :
    (fun x => Real.log (Real.cosh (g x))) ∈ measurableLinearGrowth :=
  ⟨by have := hg.1; fun_prop, .trans (isBigO_top.2 ⟨1, fun x => by
    simpa using Real.abs_log_cosh_le_abs (g x)⟩) hg.2⟩

/-- The mean of a function of one uniform sign. -/
private theorem integral_uniformOn_units_int (g : ℤˣ → ℝ) :
    ∫ u, g u ∂uniformOn (univ : Set ℤˣ) = (g 1 + g (-1)) / 2 := by
  rw [TauCeti.Probability.integral_uniformOn_univ, sum_units_int]
  simp [div_eq_inv_mul]

/-- **The second differences of the variational value:**
`𝒫(f + g) + 𝒫(f - g) ≤ 2 𝒫(f + log cosh g)`. -/
theorem perceptronParisiValue_add_add_sub_le (hf : f ∈ measurableLinearGrowth)
    (hg : g ∈ measurableLinearGrowth) (hα : 0 ≤ α) :
    perceptronParisiValue (f + g) α + perceptronParisiValue (f - g) α ≤
      2 * perceptronParisiValue (fun x => f x + Real.log (Real.cosh (g x))) α := by
  have h := integral_perceptronParisiValue_le (ν := uniformOn (univ : Set ℤˣ)) (α := α)
    (u := fun (ε : ℤˣ) => f + ((ε : ℤ) : ℝ) • g) (F := fun x => f x + Real.log (Real.cosh (g x)))
    (fun ε => add_mem hf (Submodule.smul_mem _ _ hg))
    (add_mem hf (log_cosh_mem_measurableLinearGrowth hg)) (fun x => ?_) hα
  · simp only [integral_uniformOn_units_int, Units.val_one, Int.cast_one, one_smul, Units.val_neg,
      Int.cast_neg, neg_smul, ← sub_eq_add_neg] at h
    linarith
  · simp only [integral_uniformOn_units_int, Units.val_one, Int.cast_one, one_smul, Units.val_neg,
      Int.cast_neg, neg_smul, Pi.add_apply, Pi.neg_apply, Real.exp_add, ← mul_add, mul_div_assoc,
      ← Real.cosh_eq]
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]

/-- **The second differences in a bounded direction:** if the oscillation of `g` is at most `2 C`,
then `𝒫(f + g) + 𝒫(f - g) - 2 𝒫(f) ≤ α C²`. In particular this holds for `|g| ≤ C`. -/
theorem perceptronParisiValue_add_add_sub_sub_le (hf : f ∈ measurableLinearGrowth)
    (hg : Measurable g) {C : ℝ} (hC : ∀ x y, g x - g y ≤ 2 * C) (hα : 0 ≤ α) :
    perceptronParisiValue (f + g) α + perceptronParisiValue (f - g) α -
      2 * perceptronParisiValue f α ≤ α * C ^ 2 := by
  -- subtract the constant `m`, so that the absolute value is at most `C`
  obtain ⟨m, hm⟩ : ∃ m, ∀ x, |g x - m| ≤ C := by
    have hb : BddAbove (range g) := ⟨2 * C + g 0, by rintro _ ⟨x, rfl⟩; linarith [hC x 0]⟩
    refine ⟨(⨆ x, g x) - C, fun x => abs_le.2 ⟨?_, by linarith [le_ciSup hb x]⟩⟩
    linarith [ciSup_le fun y => sub_le_iff_le_add.1 (hC y x)]
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, ∀ x, h x = g x - m := ⟨_, fun _ => rfl⟩
  simp only [← hh] at hm
  have hhm : Measurable h := by simpa only [← funext hh] using hg.sub_const m
  have hh' : h ∈ measurableLinearGrowth := ⟨hhm, isBigO_one_add_abs_of_forall_abs_le hm⟩
  have e1 : f + g = fun x => (f + h) x + m := by
    ext x
    simp only [Pi.add_apply, hh]
    ring
  have e2 : f - g = fun x => (f - h) x + -m := by
    ext x
    simp only [Pi.sub_apply, hh]
    ring
  have hp := add_mem hf hh'
  have hq := sub_mem hf hh'
  rw [e1, e2, perceptronParisiValue_add_const hp.1 hp.2 _ hα,
    perceptronParisiValue_add_const hq.1 hq.2 _ hα]
  have h1 := perceptronParisiValue_add_add_sub_le hf hh' hα
  have hle (x : ℝ) : Real.log (Real.cosh (h x)) ≤ C ^ 2 / 2 := by
    rw [Real.log_le_iff_le_exp (Real.cosh_pos _)]
    refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
    have := sq_le_sq' (abs_le.1 (hm x)).1 (abs_le.1 (hm x)).2
    linarith
  have hG := add_mem hf (log_cosh_mem_measurableLinearGrowth hh')
  have h2 := perceptronParisiValue_mono (g := fun x => f x + C ^ 2 / 2) hG
    (add_mem hf ⟨measurable_const, isBigO_one_add_abs_of_forall_abs_le fun _ => le_rfl⟩) hα
    fun x => add_le_add_right (hle x) (f x)
  rw [perceptronParisiValue_add_const hf.1 hf.2 _ hα] at h2
  replace h2 : perceptronParisiValue (fun x => f x + Real.log (Real.cosh (h x))) α ≤ _ := h2
  linarith

/-! ### Differentiability -/

/-- For `|t| ≤ 1` the second difference in the direction `t g` is at most `2 |t|` times the
increment of the variational value from `f` to `f + |t|⁻¹ log cosh (t g)`. -/
private theorem perceptronParisiValue_secondDifference_le (hf : f ∈ measurableLinearGrowth)
    (hg : g ∈ measurableLinearGrowth) (hα : 0 ≤ α) {t : ℝ} (ht : |t| ≤ 1) :
    perceptronParisiValue (f + t • g) α + perceptronParisiValue (f - t • g) α -
      2 * perceptronParisiValue f α ≤ 2 * (|t| * (perceptronParisiValue
        (fun x => f x + |t|⁻¹ * Real.log (Real.cosh (t * g x))) α -
          perceptronParisiValue f α)) := by
  have hw : (fun x => |t|⁻¹ * Real.log (Real.cosh (t * g x))) ∈ measurableLinearGrowth :=
    Submodule.smul_mem _ |t|⁻¹ (log_cosh_mem_measurableLinearGrowth (Submodule.smul_mem _ t hg))
  have h1 := perceptronParisiValue_add_add_sub_le hf (Submodule.smul_mem _ t hg) hα
  have h2 := (convexOn_perceptronParisiValue hα).2 hf (add_mem hf hw) (sub_nonneg.2 ht)
    (abs_nonneg t) (sub_add_cancel 1 |t|)
  have e : ((1 - |t|) • f + |t| • (f + fun x => |t|⁻¹ * Real.log (Real.cosh (t * g x)))) =
      fun x => f x + Real.log (Real.cosh ((t • g) x)) := by
    ext x
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have := abs_ne_zero.2 ht0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  rw [e] at h2
  simp only [smul_eq_mul] at h2
  replace h2 : _ ≤ _ + |t| * perceptronParisiValue
    (fun x => f x + |t|⁻¹ * Real.log (Real.cosh (t * g x))) α := h2
  linarith

/-- The functions `|t|⁻¹ log cosh (t y)` are between `0` and `|y|`, and tend to `0` as `t → 0`. -/
private theorem abs_inv_mul_log_cosh_le_and_tendsto (y : ℝ) :
    (∀ t : ℝ, |(|t|⁻¹ * Real.log (Real.cosh (t * y)))| ≤ |y|) ∧
      Tendsto (fun t : ℝ => |t|⁻¹ * Real.log (Real.cosh (t * y))) (𝓝 0) (𝓝 0) := by
  constructor
  · intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    rw [abs_mul, abs_inv, abs_abs]
    rw [inv_mul_le_iff₀ (abs_pos.2 ht), ← abs_mul]
    exact Real.abs_log_cosh_le_abs _
  · refine squeeze_zero (g := fun t => |t| * (y ^ 2 / 2)) (fun t => mul_nonneg
      (inv_nonneg.2 (abs_nonneg t)) (Real.log_cosh_nonneg _)) (fun t => ?_)
      ((continuous_abs.mul continuous_const).tendsto' 0 0 (by simp))
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    rw [inv_mul_le_iff₀ (abs_pos.2 ht), Real.log_le_iff_le_exp (Real.cosh_pos _)]
    refine (Real.cosh_le_exp_half_sq _).trans_eq (congrArg Real.exp ?_)
    rw [← mul_assoc, abs_mul_abs_self]
    ring

/-- The second difference in a direction of linear growth is `o(t)`. -/
private theorem isLittleO_perceptronParisiValue_secondDifference (hf : f ∈ measurableLinearGrowth)
    (hg : g ∈ measurableLinearGrowth) (hα : 0 ≤ α) :
    (fun t : ℝ => perceptronParisiValue (f + t • g) α + perceptronParisiValue (f - t • g) α -
      2 * perceptronParisiValue f α) =o[𝓝 0] fun t => t := by
  obtain ⟨C, hC, hfC⟩ := hf.2.exists_abs_le_one_add_abs
  obtain ⟨D, hD, hgD⟩ := hg.2.exists_abs_le_one_add_abs
  have hlim := tendsto_perceptronParisiValue (l := 𝓝 (0 : ℝ)) (C := C + D) hf
    (g := fun t x => f x + |t|⁻¹ * Real.log (Real.cosh (t * g x)))
    (fun t => by have := hf.1; have := hg.1; fun_prop)
    (fun t x => by
      have h1 := (abs_inv_mul_log_cosh_le_and_tendsto (g x)).1 t
      have h2 := abs_add_le (f x) (|t|⁻¹ * Real.log (Real.cosh (t * g x)))
      linarith [hfC x, hgD x]) hα
    (ae_of_all _ fun x => by
      simpa using ((abs_inv_mul_log_cosh_le_and_tendsto (g x)).2).const_add (f x))
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [hlim.eventually_lt_const (lt_add_of_pos_right _ (half_pos hc)),
    continuous_abs.continuousAt.eventually_le_const (by simp : |(0 : ℝ)| < 1)] with t h1 ht
  have h2 := (convexOn_perceptronParisiValue hα).two_mul_le_add_sub (x := f) (v := t • g)
    (add_mem hf (Submodule.smul_mem _ t hg)) (sub_mem hf (Submodule.smul_mem _ t hg))
  rw [Real.norm_of_nonneg (by linarith), Real.norm_eq_abs]
  refine (perceptronParisiValue_secondDifference_le hf hg hα ht).trans ?_
  have := mul_le_mul_of_nonneg_left h1.le (abs_nonneg t)
  linarith

/-- **The variational value is differentiable along every line** in the space of the measurable
functions of linear growth. -/
theorem differentiable_perceptronParisiValue_add_smul (hf : f ∈ measurableLinearGrowth)
    (hg : g ∈ measurableLinearGrowth) (hα : 0 ≤ α) :
    Differentiable ℝ fun t : ℝ => perceptronParisiValue (f + t • g) α := by
  have hmem := fun t : ℝ => add_mem hf (Submodule.smul_mem _ t hg)
  have hconv : ConvexOn ℝ univ fun t : ℝ => perceptronParisiValue (f + t • g) α :=
    ⟨convex_univ, fun s _ t _ a b ha hb hab => by
      have h := (convexOn_perceptronParisiValue hα).2 (hmem s) (hmem t) ha hb hab
      rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, smul_smul, smul_smul,
        ← add_smul] at h⟩
  intro t
  refine hconv.differentiableAt_of_isLittleO univ_mem
    ((hconv.continuousOn isOpen_univ).continuousAt univ_mem)
    ((isLittleO_perceptronParisiValue_secondDifference (hmem t) hg hα).congr_left fun s => ?_)
  rw [add_smul, sub_smul, ← add_assoc f, ← add_sub_assoc f]

section Directions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E →ₗ[ℝ] ℝ → ℝ}

/-- For bounded directions that depend linearly on `v`, the function `v ↦ 𝒫(f + L v)` is convex and
Lipschitz continuous. -/
theorem convexOn_and_lipschitzWith_perceptronParisiValue_add_linearMap
    (hf : f ∈ measurableLinearGrowth) (hL : ∀ v, Measurable (L v)) {B : ℝ≥0}
    (hB : ∀ v x, |L v x| ≤ B * ‖v‖) (hα : 0 ≤ α) :
    ConvexOn ℝ univ (fun v => perceptronParisiValue (f + L v) α) ∧
      LipschitzWith (α.toNNReal * B) fun v => perceptronParisiValue (f + L v) α := by
  have hmem (v : E) : f + L v ∈ measurableLinearGrowth :=
    add_mem hf ⟨hL v, isBigO_one_add_abs_of_forall_abs_le (hB v)⟩
  refine ⟨⟨convex_univ, fun v _ w _ a b ha hb hab => ?_⟩, .of_dist_le_mul fun v w => ?_⟩
  · have h := (convexOn_perceptronParisiValue hα).2 (hmem v) (hmem w) ha hb hab
    rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, ← map_smul, ← map_smul,
      ← map_add] at h
  · simp only [NNReal.coe_mul, Real.coe_toNNReal _ hα, dist_eq_norm, mul_assoc]
    refine abs_perceptronParisiValue_sub_le (hmem v).1 (hmem v).2 (hmem w).1 (hmem w).2 hα
      fun k ζ q _ _ => abs_stepPathRecursion_sub_le_of_forall_abs_sub_le (hmem v).1 (hmem v).2
        (hmem w).1 (hmem w).2 (fun x => ?_) 1 k ζ q
    simpa using hB (v - w) x

/-- **The variational value has a Lipschitz derivative in bounded directions.** Let `L` be a linear
map from a normed space `E` to the bounded measurable functions, such that the oscillation of `L v`
is at most `2 C ‖v‖`. If `α C² ≤ K`, then `v ↦ 𝒫(f + L v)` is Fréchet differentiable on `E`, and
its derivative is `K`-Lipschitz. -/
theorem lipschitzSmoothWith_perceptronParisiValue_add_linearMap (hf : f ∈ measurableLinearGrowth)
    (hL : ∀ v, Measurable (L v)) {B : ℝ≥0} (hB : ∀ v x, |L v x| ≤ B * ‖v‖) {C : ℝ}
    (hC : ∀ v x y, L v x - L v y ≤ 2 * (C * ‖v‖)) (hα : 0 ≤ α) {K : ℝ≥0} (hK : α * C ^ 2 ≤ K) :
    LipschitzSmoothWith ℝ K (fun v => perceptronParisiValue (f + L v) α) ∧
      LipschitzWith K (fderiv ℝ fun v => perceptronParisiValue (f + L v) α) := by
  obtain ⟨hconv, hlip⟩ :=
    convexOn_and_lipschitzWith_perceptronParisiValue_add_linearMap hf hL hB hα
  have h := hconv.lipschitzSmoothWith_of_add_sub_two_mul_le (K := K) hlip.continuous fun v w => by
    have h1 := perceptronParisiValue_add_add_sub_sub_le
      (add_mem hf ⟨hL v, isBigO_one_add_abs_of_forall_abs_le (hB v)⟩) (hL w) (hC w) hα
    simp only [add_assoc f, add_sub_assoc f, ← map_add, ← map_sub] at h1
    refine h1.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hK (sq_nonneg _)))
  exact ⟨h, hconv.lipschitzWith_fderiv h⟩

/-- **The variational value on the bounded continuous functions** with the supremum norm is Fréchet
differentiable, and its derivative is `α`-Lipschitz. -/
theorem lipschitzSmoothWith_perceptronParisiValue_boundedContinuousFunction (hα : 0 ≤ α) :
    LipschitzSmoothWith ℝ α.toNNReal (fun g : ℝ →ᵇ ℝ => perceptronParisiValue g α) ∧
      LipschitzWith α.toNNReal (fderiv ℝ fun g : ℝ →ᵇ ℝ => perceptronParisiValue g α) := by
  obtain ⟨L, hL⟩ : ∃ L : (ℝ →ᵇ ℝ) →ₗ[ℝ] ℝ → ℝ, ∀ g, L g = ⇑g :=
    ⟨{ toFun := fun g => ⇑g, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      fun _ => rfl⟩
  have h := lipschitzSmoothWith_perceptronParisiValue_add_linearMap (L := L) (B := 1) (C := 1)
    (K := α.toNNReal) (zero_mem measurableLinearGrowth)
    (fun g => by simpa only [hL] using g.continuous.measurable)
    (fun g x => by simpa only [hL, NNReal.coe_one, one_mul, Real.norm_eq_abs] using
      g.norm_coe_le_norm x)
    (fun g x y => by
      rw [hL]
      linarith [(abs_le.1 (g.norm_coe_le_norm x)).2, (abs_le.1 (g.norm_coe_le_norm y)).1])
    hα (by rw [one_pow, mul_one, Real.coe_toNNReal _ hα])
  simpa only [hL, zero_add] using h

/-- **Proposition 7.1 of Fu and Sohn.** Let `g i`, for `i` in a finite type, be measurable functions
with values in `[a i, b i]`. The function `c ↦ 𝒫(f + ∑ i, c i g i)` on the Euclidean space is
differentiable, and its derivative is Lipschitz with the constant `α / 4 ∑ i, (b i - a i) ^ 2`. -/
theorem lipschitzSmoothWith_perceptronParisiValue_add_sum {ι : Type*} [Fintype ι]
    (hf : f ∈ measurableLinearGrowth) {g : ι → ℝ → ℝ} (hg : ∀ i, Measurable (g i)) {a b : ι → ℝ}
    (hab : ∀ i x, g i x ∈ Icc (a i) (b i)) (hα : 0 ≤ α) {K : ℝ≥0}
    (hK : α / 4 * ∑ i, (b i - a i) ^ 2 ≤ K) :
    LipschitzSmoothWith ℝ K (fun c : EuclideanSpace ℝ ι =>
        perceptronParisiValue (f + ∑ i, c i • g i) α) ∧
      LipschitzWith K (fderiv ℝ fun c : EuclideanSpace ℝ ι =>
        perceptronParisiValue (f + ∑ i, c i • g i) α) := by
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ → ℝ, ∀ c, L c = ∑ i, c i • g i :=
    ⟨(Fintype.linearCombination ℝ g).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap,
      fun c => by simp [Fintype.linearCombination_apply]⟩
  -- the Cauchy-Schwarz inequality for a sum of bounded functions
  have hcs (c : EuclideanSpace ℝ ι) (w r : ι → ℝ) (hw : ∀ i, |w i| ≤ r i) :
      ∑ i, c i * w i ≤ √(∑ i, r i ^ 2) * ‖c‖ := by
    rw [EuclideanSpace.norm_eq, mul_comm]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simp only [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      sq_le_sq' (abs_le.1 (hw i)).1 (abs_le.1 (hw i)).2)) (Real.sqrt_nonneg _)
  simp only [← hL]
  refine lipschitzSmoothWith_perceptronParisiValue_add_linearMap hf (fun c => ?_)
    (B := (√(∑ i, max |a i| |b i| ^ 2)).toNNReal) (fun c x => ?_)
    (C := √(∑ i, (b i - a i) ^ 2) / 2) (fun c x y => ?_) hα ?_
  · rw [hL]
    fun_prop
  · have hle (i : ι) := abs_le_max_abs_abs (hab i x).1 (hab i x).2
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), hL, Finset.sum_apply, abs_le']
    refine ⟨hcs c (fun i => g i x) _ hle, ?_⟩
    simpa using hcs (-c) (fun i => g i x) _ hle
  · rw [hL, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    refine (hcs c (fun i => g i x - g i y) (fun i => b i - a i) fun i => ?_).trans_eq (by ring)
    exact abs_sub_le_iff.2 ⟨by linarith [(hab i x).2, (hab i y).1],
      by linarith [(hab i x).1, (hab i y).2]⟩
  · rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    linarith

end Directions

end SpinGlasses
