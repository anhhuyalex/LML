/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.ForMathlib.Analysis.Convex.SecondDifference
public import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
public import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionMixture
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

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
at every activation of linear growth. On the bounded continuous functions with the supremum norm it
is Fréchet differentiable. The argument uses neither a minimizing path nor the derivative of the
recursion.

## Main results

* `SpinGlasses.convexOn_perceptronParisiValue`: convexity in the activation.
* `SpinGlasses.integral_perceptronParisiValue_le`: the bound for mixtures.
* `SpinGlasses.differentiable_perceptronParisiValue_add_smul`: differentiability along lines.
* `SpinGlasses.differentiable_perceptronParisiValue_boundedContinuousFunction`: Fréchet
  differentiability in the supremum norm.

## References

* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Proposition 7.1, for
  finitely many bounded Lipschitz directions. The proposition also gives a Lipschitz constant of the
  gradient; that bound is not stated here.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction

namespace SpinGlasses

variable {f g : ℝ → ℝ} {α : ℝ} {N M : ℕ}

/-! ### The free energy as a function of the activation -/

/-- The free energy is the logarithm of a mean over uniformly distributed spins. -/
theorem perceptronFreeEnergy_eq_log_integral_uniformOn (f : ℝ → ℝ) (x : Fin M → Fin N → ℝ) :
    perceptronFreeEnergy f x = Real.log (∫ σ, Real.exp (∑ a, f patternField[N, σ, x a])
      ∂uniformOn (univ : Set (Fin N → ℤˣ))) := by
  rw [TauCeti.Probability.integral_uniformOn_univ, perceptronFreeEnergy_def]
  simp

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
  simp only [perceptronFreeEnergy_eq_log_integral_uniformOn]
  exact Real.log_le_log (integral_exp_pos .of_finite) (integral_mono .of_finite .of_finite
    fun σ => Real.exp_le_exp.2 (Finset.sum_le_sum fun a _ => h _))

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

/-- For a bounded `g` the second difference is at most `α C²`, if `|g| ≤ C`. -/
theorem perceptronParisiValue_add_add_sub_sub_le (hf : f ∈ measurableLinearGrowth)
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (hα : 0 ≤ α) :
    perceptronParisiValue (f + g) α + perceptronParisiValue (f - g) α -
      2 * perceptronParisiValue f α ≤ α * C ^ 2 := by
  have hg' : g ∈ measurableLinearGrowth := ⟨hg, isBigO_one_add_abs_of_forall_abs_le hC⟩
  have h1 := perceptronParisiValue_add_add_sub_le hf hg' hα
  have hle (x : ℝ) : Real.log (Real.cosh (g x)) ≤ C ^ 2 / 2 := by
    rw [Real.log_le_iff_le_exp (Real.cosh_pos _)]
    refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
    have := sq_le_sq' (abs_le.1 (hC x)).1 (abs_le.1 (hC x)).2
    linarith
  have hG := add_mem hf (log_cosh_mem_measurableLinearGrowth hg')
  have h2 := abs_perceptronParisiValue_sub_le (ε := C ^ 2 / 2) hG.1 hG.2 hf.1 hf.2 hα
    fun k ζ q _ _ => abs_stepPathRecursion_sub_le_of_forall_abs_sub_le hG.1 hG.2 hf.1 hf.2
      (fun x => by simpa [abs_of_nonneg (Real.log_cosh_nonneg _)] using hle x) 1 k ζ q
  have h3 : perceptronParisiValue (fun x => f x + Real.log (Real.cosh (g x))) α - _ ≤ _ :=
    (abs_le.1 h2).2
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

/-- **The variational value is Fréchet differentiable on the bounded continuous functions,** with
the supremum norm. -/
theorem differentiable_perceptronParisiValue_boundedContinuousFunction (hα : 0 ≤ α) :
    Differentiable ℝ fun g : ℝ →ᵇ ℝ => perceptronParisiValue g α := by
  have hmem (g : ℝ →ᵇ ℝ) : ⇑g ∈ measurableLinearGrowth :=
    ⟨g.continuous.measurable, isBigO_one_add_abs_of_forall_abs_le g.norm_coe_le_norm⟩
  have hconv : ConvexOn ℝ univ fun g : ℝ →ᵇ ℝ => perceptronParisiValue g α :=
    ⟨convex_univ, fun g _ h _ a b ha hb hab =>
      (convexOn_perceptronParisiValue hα).2 (hmem g) (hmem h) ha hb hab⟩
  have hlip : LipschitzWith α.toNNReal fun g : ℝ →ᵇ ℝ => perceptronParisiValue g α :=
    .of_dist_le_mul fun g h => by
      rw [Real.coe_toNNReal _ hα, Real.dist_eq, dist_eq_norm]
      exact abs_perceptronParisiValue_sub_le (hmem g).1 (hmem g).2 (hmem h).1 (hmem h).2 hα
        fun k ζ q _ _ => abs_stepPathRecursion_sub_le_of_forall_abs_sub_le (hmem g).1 (hmem g).2
          (hmem h).1 (hmem h).2 (g - h).norm_coe_le_norm 1 k ζ q
  intro f
  refine hconv.differentiableAt_of_isLittleO univ_mem hlip.continuous.continuousAt
    (IsBigO.trans_isLittleO (g := fun g : ℝ →ᵇ ℝ => ‖g‖ ^ 2) (.of_bound α (.of_forall fun g => ?_))
      ((isLittleO_norm_pow_id one_lt_two)))
  have h1 := hconv.two_mul_le_add_sub (mem_univ (f + g)) (mem_univ (f - g))
  rw [Real.norm_of_nonneg (by linarith), norm_pow, norm_norm]
  exact perceptronParisiValue_add_add_sub_sub_le (hmem f) (hmem g).1 g.norm_coe_le_norm hα

end SpinGlasses
