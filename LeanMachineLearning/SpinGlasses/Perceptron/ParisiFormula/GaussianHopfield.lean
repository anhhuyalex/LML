/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestrictedBoltzmannMachine
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Variance
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SubGaussianPatternLaw
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricInstability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryQuadraticGrowth
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# The Hopfield model with Gaussian patterns

The Hopfield model with the patterns `x a` and the inverse temperature `b` has the energy
`b / (2 N) ∑ a, (∑ i, σ i x a i)²`. This is the Ising perceptron with the activation
`f y = b y² / 2`, and it is also the restricted Boltzmann machine with standard Gaussian hidden
units and the couplings `√b N^{-1/2} x a i`. For patterns with independent standard Gaussian entries
and `b < 1`, the functions `f` and `exp f` are integrable for the Gaussian law. So the Parisi
formula for the perceptron gives the limit of the free energy at every load `α = lim M / N`.

The high-temperature phase is `b (1 + √α) ≤ 1`. With `L = b / (1 - b)` this is `α L² ≤ 1`. In this
region the constant path `0` is a minimizer, because `L` bounds the second derivatives of all
functions in the recursion. For `α L² > 1` the value at a small constant path `c` is smaller: the
pattern term decreases by `α L² c² / 4` and the entropy increases by `c² / 4`, to the leading order.

The same holds for patterns with independent sub-Gaussian entries of variance `1`, if `v b < 1` for
the sub-Gaussian parameter `v`. For random signs `v = 1`, so the limit and the exact
high-temperature phase are the same as for Gaussian entries, for all `b < 1`. The annealed limit for
random signs and `b (1 + √α) < 1` is also proved with the second moment method, see
`SpinGlasses.tendsto_hopfield_freeEnergy_zero_field`. For Gaussian patterns the file
`QuadraticFreeEnergyLimit.lean` treats all `b ≥ 0`. For random signs and `b > 1` the
limit is a different number at a small load, see `HopfieldSignPatternGap.lean`.

## Main results

* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_half_mul_sq`,
  `SpinGlasses.tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub`: the limit for `b < 1`.
* `SpinGlasses.perceptronParisiValue_half_mul_sq_of_nonpos`: the annealed value for `b ≤ 0` and
  `α b² ≤ 1`.
* `SpinGlasses.IsMonotonePath.ae_eq_zero_half_mul_sq`: uniqueness of the minimizer for
  `b < 1` and `b (1 + √α) ≤ 1`.
* `SpinGlasses.perceptronParisiValue_half_mul_sq_eq_iff`: when the variational value is annealed.
* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_half_mul_sq_iff`: **the high-temperature phase
  is exactly `b (1 + √α) ≤ 1`**.
* `SpinGlasses.tendsto_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF`,
  `SpinGlasses.tendsto_integral_perceptronFreeEnergy_half_mul_sq_iff_of_hasSubgaussianMGF`: the
  limit and the high-temperature phase for sub-Gaussian entries.
* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_half_mul_sq_rademacher_iff`: the
  high-temperature phase for random signs.
* `SpinGlasses.bipartiteFreeEnergy_rademacherMeasure_gaussianReal`,
  `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_gaussianReal_iff`: the same for the restricted
  Boltzmann machine with Gaussian hidden units.

## References

* F. Camilli, P. Contucci, E. Mingione, *The solution of the Hopfield model with Gaussian patterns*,
  2026, arXiv:2610.32618.
* A. Barra, F. Guerra, *About the ergodic regime in the analogical Hopfield neural networks. Moments
  of the partition function*, 2008, arXiv:0911.3515.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
open TauCeti.Probability (rademacherMeasure)

namespace SpinGlasses

open scoped IsingPerturbation

variable {α β b c : ℝ}

/-! ### The recursion at constant paths -/

/-- The data of the constant path `c`, with one interval. -/
local macro "κ[" c:term "]" : term => `(fun p : ℕ => if p = 0 then (0 : ℝ) else $c)

/-- **The recursion at a constant path for a quadratic activation.** -/
theorem stepPathRecursion_const_half_mul_sq (hc : 0 ≤ c) (hc1 : c ≤ 1) (hb : b * (1 - c) < 1) :
    stepPathRecursion (fun y => b / 2 * y ^ 2) 1 1 (fun p => p) κ[c] =
      b * c / (2 * (1 - b * (1 - c))) - Real.log (1 - b * (1 - c)) / 2 := by
  have hs : √(1 - c) ^ 2 = 1 - c := Real.sq_sqrt (sub_nonneg.2 hc1)
  have hb' : b * √(1 - c) ^ 2 < 1 := by rwa [hs]
  rw [stepPathRecursion_of_one_interval _ _ (isStepPath_const hc)]
  simp only [one_ne_zero, ite_false]
  simp only [log_integral_exp_half_mul_sq_gaussianReal hb', hs, mul_pow,
    Real.sq_sqrt hc]
  have hi := TauCeti.integrable_pow_gaussianReal 0 1 2
  rw [integral_sub ((hi.const_mul c).const_mul _) (integrable_const _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_sq_gaussianReal_zero_one]
  ring

/-- **The recursion at a small constant path for a quadratic activation:** for `0 ≤ b < 1` and
`L = b / (1 - b)`, the value at the path `c` is at most the value at the zero path minus
`L² c² / (2 (1 + L c) (2 + L c))`. -/
theorem stepPathRecursion_const_half_mul_sq_le (hb0 : 0 ≤ b) (hb : b < 1) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) : stepPathRecursion (fun y => b / 2 * y ^ 2) 1 1 (fun p => p) κ[c] ≤
      stepPathRecursion (fun y => b / 2 * y ^ 2) 1 1 (fun p => p) κ[0] -
        c ^ 2 * ((b / (1 - b)) ^ 2 / (2 * (1 + b / (1 - b) * c) * (2 + b / (1 - b) * c))) := by
  have h1 : 0 < 1 - b := sub_pos.2 hb
  set u := b / (1 - b) * c with hu
  have hu0 : 0 ≤ u := by positivity
  have h2 : 1 - b * (1 - c) = (1 - b) * (1 + u) := by
    rw [hu]
    field_simp
    ring
  have h3 := Real.le_log_one_add_of_nonneg hu0
  rw [stepPathRecursion_const_half_mul_sq hc hc1 (by nlinarith),
    stepPathRecursion_const_half_mul_sq le_rfl zero_le_one (by linarith), h2,
    Real.log_mul h1.ne' (by positivity)]
  have h4 : b * c / (2 * ((1 - b) * (1 + u))) = u / (2 * (1 + u)) := by
    rw [hu]
    field_simp
  have h5 : c ^ 2 * ((b / (1 - b)) ^ 2 / (2 * (1 + u) * (2 + u))) =
      u ^ 2 / (2 * (1 + u) * (2 + u)) := by
    rw [mul_div_assoc', ← mul_pow, mul_comm c, ← hu]
  have h6 : u / (2 * (1 + u)) - 2 * u / (u + 2) / 2 = -(u ^ 2 / (2 * (1 + u) * (2 + u))) := by
    field_simp
    ring
  rw [h4, h5]
  simp only [mul_zero, zero_div, sub_zero, mul_one, zero_sub]
  linarith

/-! ### The free energy -/

/-- **The free energy of the Hopfield model** is the free energy of the Ising perceptron with the
activation `y ↦ b y² / 2`: the energy of a configuration `σ` is `b / (2 N) ∑ a, (∑ i, σ i x a i)²`
for the patterns `x a`. -/
theorem perceptronFreeEnergy_half_mul_sq {N M : ℕ} (b : ℝ) (x : Fin M → Fin N → ℝ) :
    perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x = Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
      Real.exp (b / (2 * N) * ∑ a, (∑ i, ((σ i : ℤ) : ℝ) * x a i) ^ 2)) := by
  rw [perceptronFreeEnergy_def]
  refine congrArg (fun S => Real.log ((2 ^ N)⁻¹ * S)) (Finset.sum_congr rfl fun σ _ => ?_)
  rw [Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  simp only [dotProduct, mul_assoc, ← Finset.mul_sum]
  rw [mul_pow, inv_pow, Real.sq_sqrt N.cast_nonneg]
  ring

/-- The activation `y ↦ b y² / 2` and its exponential are integrable for the Gaussian law if
`b < 1`. -/
theorem integrable_and_integrable_exp_half_mul_sq (hb : b < 1) :
    Integrable (fun y => b / 2 * y ^ 2) (gaussianReal 0 1) ∧
      Integrable (fun y => Real.exp (b / 2 * y ^ 2)) (gaussianReal 0 1) :=
  ⟨(TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _,
    integrable_exp_mul_sq_gaussianReal (by linarith)⟩

/-- **The free energy of the Hopfield model with Gaussian patterns, at every load.** Let `b < 1` be
the inverse temperature, and let `M N / N → α` with `α ≥ 0`. Then the mean free energy per spin
converges to the variational value of the Ising perceptron with the activation `y ↦ b y² / 2`. The
number `b` may be negative; then the energy favors spins that are orthogonal to all patterns. -/
theorem tendsto_integral_perceptronFreeEnergy_half_mul_sq {M : ℕ → ℕ} (hb : b < 1)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂patternLaw[M N, N]) atTop (𝓝 (perceptronParisiValue (fun y => b / 2 * y ^ 2) α)) :=
  have h := integrable_and_integrable_exp_half_mul_sq hb
  tendsto_integral_perceptronFreeEnergy_of_integrable (by fun_prop) h.1 h.2 hM

/-- **The free energy of the Hopfield model with Gaussian patterns converges in `L¹`** if `b < 1`
and `M N / N → α`. So it is self-averaging. -/
theorem tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub {M : ℕ → ℕ} (hb : b < 1)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x -
      perceptronParisiValue (fun y => b / 2 * y ^ 2) α| ∂patternLaw[M N, N]) atTop (𝓝 0) :=
  have h := integrable_and_integrable_exp_half_mul_sq hb
  tendsto_integral_abs_perceptronFreeEnergy_sub_of_integrable (by fun_prop) h.1 h.2 hM

/-- The annealed value: `log 𝔼 exp (b G² / 2) = - log (1 - b) / 2`. -/
private theorem log_integral_exp_half_mul_sq (hb : b < 1) :
    Real.log (∫ y, Real.exp (b / 2 * y ^ 2) ∂gaussianReal 0 1) = -(Real.log (1 - b) / 2) := by
  simpa using log_integral_exp_half_mul_sq_gaussianReal (b := b) (s := 1) (by simpa using hb) 0

/-- The condition `α L² ≤ 1` with `L = b / (1 - b)` is `b (1 + √α) ≤ 1`. -/
private theorem mul_div_sq_le_one_iff (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb : b < 1) :
    α * (b / (1 - b)) ^ 2 ≤ 1 ↔ b * (1 + √α) ≤ 1 := by
  have h1 : 0 < 1 - b := sub_pos.2 hb
  have e : α * (b / (1 - b)) ^ 2 = (√α * b / (1 - b)) ^ 2 := by
    rw [mul_div_assoc, mul_pow, Real.sq_sqrt hα]
  rw [e, sq_le_one_iff₀ (by positivity), div_le_one h1]
  constructor <;> intro h <;> linarith

/-- The function `b y² / 2` is twice differentiable with the second derivative `b`. -/
private theorem differentiable_and_deriv_deriv_half_mul_sq (b : ℝ) :
    Differentiable ℝ (fun y => b / 2 * y ^ 2) ∧ Differentiable ℝ (deriv fun y => b / 2 * y ^ 2) ∧
      ∀ x, deriv (deriv fun y => b / 2 * y ^ 2) x = b := by
  have h1 (x : ℝ) : HasDerivAt (fun y => b / 2 * y ^ 2) (b * x) x :=
    (((hasDerivAt_id x).pow 2).const_mul (b / 2)).congr_deriv (by
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      ring)
  have e1 : deriv (fun y => b / 2 * y ^ 2) = fun x => b * x := funext fun x => (h1 x).deriv
  have h2 (x : ℝ) : HasDerivAt (fun x => b * x) b x := by
    simpa using (hasDerivAt_id x).const_mul b
  exact ⟨fun x => (h1 x).differentiableAt, e1 ▸ fun x => (h2 x).differentiableAt,
    fun x => by rw [e1, (h2 x).deriv]⟩

/-- The curvature bound `b / (1 - b)` for `b y² / 2` with `0 ≤ b < 1`. -/
theorem hasCurvatureBound_half_mul_sq (hb0 : 0 ≤ b) (hb : b < 1) :
    HasCurvatureBound (fun y => b / 2 * y ^ 2) (b / (1 - b)) :=
  have ⟨h1, h2, h3⟩ := differentiable_and_deriv_deriv_half_mul_sq b
  .of_abs_deriv_deriv_le h1 h2 (fun x => by rw [h3, abs_of_nonneg hb0]) hb

/-- The curvature bound `-b` for `b y² / 2` with `b ≤ 0`. -/
theorem hasCurvatureBound_half_mul_sq_of_nonpos (hb : b ≤ 0) :
    HasCurvatureBound (fun y => b / 2 * y ^ 2) (-b) :=
  have ⟨h1, h2, h3⟩ := differentiable_and_deriv_deriv_half_mul_sq b
  .of_deriv_deriv_mem_Icc_neg h1 h2 fun x => by rw [h3, neg_neg]; exact ⟨le_rfl, hb⟩

/-- **The annealed value for a negative parameter.** Let `b ≤ 0` and `α b² ≤ 1`. The variational
value for `f y = b y² / 2` is `-(α / 2) log (1 - b)`. The condition is sufficient, and no claim is
made that it is necessary. -/
theorem perceptronParisiValue_half_mul_sq_of_nonpos (hα : 0 ≤ α) (hb : b ≤ 0)
    (hαb : α * b ^ 2 ≤ 1) :
    perceptronParisiValue (fun y => b / 2 * y ^ 2) α = -(α / 2 * Real.log (1 - b)) := by
  rw [(hasCurvatureBound_half_mul_sq_of_nonpos hb).perceptronParisiValue_eq (fun x => by simp) hα
    (by rwa [neg_sq]), log_integral_exp_half_mul_sq (hb.trans_lt one_pos)]
  ring

/-- **When the variational value of a quadratic activation is annealed.** Let `α ≥ 0` and
`0 ≤ b < 1`. The variational value for `f y = b y² / 2` is `α log 𝔼 exp f(G) = -(α / 2) log (1 - b)`
if and only if `b (1 + √α) ≤ 1`. If this condition fails, then a small constant path has a smaller
value than the zero path. -/
theorem perceptronParisiValue_half_mul_sq_eq_iff (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb : b < 1) :
    perceptronParisiValue (fun y => b / 2 * y ^ 2) α = -(α / 2 * Real.log (1 - b)) ↔
      b * (1 + √α) ≤ 1 := by
  have hv : -(α / 2 * Real.log (1 - b)) =
      α * Real.log (∫ y, Real.exp (b / 2 * y ^ 2) ∂gaussianReal 0 1) := by
    rw [log_integral_exp_half_mul_sq hb]
    ring
  rw [hv, ← mul_div_sq_le_one_iff hα hb0 hb]
  constructor
  · contrapose!
    intro h
    obtain ⟨hi, he⟩ := integrable_and_integrable_exp_half_mul_sq hb
    refine (perceptronParisiValue_lt_of_eventually_stepPathRecursion_const_le
      (by fun_prop) hi he hα (fun ε hε => ?_) h).ne
    have hc : Tendsto (fun s : ℝ => (b / (1 - b)) ^ 2 /
        (2 * (1 + b / (1 - b) * s) * (2 + b / (1 - b) * s))) (𝓝 0)
          (𝓝 ((b / (1 - b)) ^ 2 / 4)) := by
      refine tendsto_const_nhds.div (Continuous.tendsto' (by fun_prop) _ _ (by norm_num))
        (by norm_num)
    filter_upwards [hc.eventually_const_lt (sub_lt_self _ hε),
      eventually_lt_nhds (one_pos (α := ℝ))] with s hs hs1 hs0
    refine (stepPathRecursion_const_half_mul_sq_le hb0 hb hs0 hs1.le).trans ?_
    gcongr
  · exact (hasCurvatureBound_half_mul_sq hb0 hb).perceptronParisiValue_eq (fun x => by simp) hα

/-- **Uniqueness of the minimizer in the high-temperature phase.** Let `α ≥ 0`, `0 ≤ b < 1` and
`b (1 + √α) ≤ 1`. Then the constant path `0` is the only minimizer of the variational formula for
`f y = b y² / 2`, up to null sets. -/
theorem IsMonotonePath.ae_eq_zero_half_mul_sq (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb : b < 1)
    (hαb : b * (1 + √α) ≤ 1) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (hqP : ((α * monotonePathRecursion (fun y => b / 2 * y ^ 2) 1 q : ℝ) : EReal) +
      isingEntropy q = perceptronParisiValue (fun y => b / 2 * y ^ 2) α) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = 0 := by
  exact (hasCurvatureBound_half_mul_sq hb0 hb).ae_eq_zero (fun x => by simp) hα
    ((mul_div_sq_le_one_iff hα hb0 hb).2 hαb) hq hqP

/-- **The high-temperature phase of the Hopfield model with Gaussian patterns** (Camilli, Contucci
and Mingione). Let `0 ≤ b < 1` and `M N / N → α`. The mean free energy per spin converges to the
annealed value `-(α / 2) log (1 - b)` if and only if `b (1 + √α) ≤ 1`. The boundary belongs to the
phase. For `b ≥ 1` and `α > 0` the annealed value is infinite. -/
theorem tendsto_integral_perceptronFreeEnergy_half_mul_sq_iff {M : ℕ → ℕ} (hb0 : 0 ≤ b)
    (hb : b < 1) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂patternLaw[M N, N]) atTop (𝓝 (-(α / 2 * Real.log (1 - b)))) ↔ b * (1 + √α) ≤ 1 := by
  have h := tendsto_integral_perceptronFreeEnergy_half_mul_sq hb hM
  exact Iff.trans ⟨fun h' => tendsto_nhds_unique h h', fun e => e ▸ h⟩
    (perceptronParisiValue_half_mul_sq_eq_iff (nonneg_of_tendsto_natCast_div hM) hb0 hb)

/-! ### Patterns with sub-Gaussian entries -/

section SubGaussian

variable {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)] {v : ℝ≥0}
  {M : ℕ → ℕ}

/-- **The free energy of the Hopfield model with sub-Gaussian patterns, at every load.** The entries
of the patterns are independent, and the entry `i` of the pattern `a` has the law `μ N a i` with
variance `1`, which is sub-Gaussian with the parameter `v`. Let `v b < 1` and `M N / N → α`. Then
the free energy per spin converges, in `L¹` and in mean, to the same value as for Gaussian patterns.
The number `b` may be negative. -/
theorem tendsto_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hb : v * b < 1) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x -
      perceptronParisiValue (fun y => b / 2 * y ^ 2) α|
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop
        (𝓝 (perceptronParisiValue (fun y => b / 2 * y ^ 2) α)) := by
  refine tendsto_perceptronFreeEnergy_of_isBigO_sq (A := 0) hμ h2 (by fun_prop)
    (.of_forall fun x => by fun_prop) hb (fun x => (zero_add _).ge)
      (Asymptotics.IsBigO.const_mul_left (Asymptotics.isBigO_top.2 ⟨1, fun x => ?_⟩) _) hM
  rw [Real.norm_of_nonneg (sq_nonneg x), Real.norm_of_nonneg (by positivity), one_mul]
  exact le_add_of_nonneg_left zero_le_one

/-- **The high-temperature phase of the Hopfield model with sub-Gaussian patterns.** Let the
patterns be as in `tendsto_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF`, let `0 ≤ b` and
`v b < 1`, and let `M N / N → α`. The mean free energy per spin converges to the annealed value of
Gaussian patterns, `-(α / 2) log (1 - b)`, if and only if `b (1 + √α) ≤ 1`. -/
theorem tendsto_integral_perceptronFreeEnergy_half_mul_sq_iff_of_hasSubgaussianMGF
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hb0 : 0 ≤ b) (hb : v * b < 1) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop
        (𝓝 (-(α / 2 * Real.log (1 - b)))) ↔ b * (1 + √α) ≤ 1 := by
  -- the variance is at most the sub-Gaussian parameter
  have hv : 1 ≤ (v : ℝ) := by
    have h := hμ 1 0 0
    have h' := HasSubgaussianMGF.variance_le (X := id) (c := v) (P := μ 1 0 0)
      (by simpa only [h.integral_eq_zero, sub_zero] using h)
    rw [variance_of_integral_eq_zero h.aemeasurable h.integral_eq_zero] at h'
    simpa only [id_eq, h2] using h'
  have h := (tendsto_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF hμ h2 hb hM).2
  exact Iff.trans ⟨fun h' => tendsto_nhds_unique h h', fun e => e ▸ h⟩
    (perceptronParisiValue_half_mul_sq_eq_iff (nonneg_of_tendsto_natCast_div hM) hb0
      ((le_mul_of_one_le_left hb0 hv).trans_lt hb))

/-- **The high-temperature phase of the Hopfield model with random signs.** Let `0 ≤ b < 1` and
`M N / N → α`. For patterns with independent uniform signs, the mean free energy per spin converges
to `-(α / 2) log (1 - b)` if and only if `b (1 + √α) ≤ 1`. -/
theorem tendsto_integral_perceptronFreeEnergy_half_mul_sq_rademacher_iff (hb0 : 0 ≤ b) (hb : b < 1)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure)) atTop
        (𝓝 (-(α / 2 * Real.log (1 - b)))) ↔ b * (1 + √α) ≤ 1 :=
  tendsto_integral_perceptronFreeEnergy_half_mul_sq_iff_of_hasSubgaussianMGF (v := 1)
    (μ := fun _ _ _ => rademacherMeasure)
    (fun _ _ _ => TauCeti.Probability.hasSubgaussianMGF_id_rademacherMeasure)
    (fun _ _ _ => by simp [TauCeti.Probability.integral_pow_rademacherMeasure]) hb0
    (by simpa using hb) hM

end SubGaussian

/-! ### Gaussian hidden units -/

/-- **The restricted Boltzmann machine with standard Gaussian hidden units is the Hopfield model:**
for visible signs and the couplings `β N^{-1/2} x a i`, the free energy is that of the Hopfield
model with the patterns `x a` at the inverse temperature `β²`. This holds for every matrix `x`. -/
theorem bipartiteFreeEnergy_rademacherMeasure_gaussianReal {N M : ℕ} (β : ℝ)
    (x : Fin M → Fin N → ℝ) :
    bipartiteFreeEnergy (fun _ => rademacherMeasure) (fun _ => gaussianReal 0 1)
      ((β / √N) • Matrix.of x) = perceptronFreeEnergy (fun y => β ^ 2 / 2 * y ^ 2) x := by
  rw [bipartiteFreeEnergy_rademacherMeasure fun y => integrable_exp_mul_gaussianReal _]
  refine congrArg (perceptronFreeEnergy · x) (funext fun y => ?_)
  rw [cgf_gaussianReal HasLaw.id]
  simp
  ring

/-- **The exact annealed region for Gaussian hidden units.** Let the visible units be uniform signs,
let the hidden units be standard Gaussian variables, let `β² < 1` and `M N / N → α`. The mean free
energy per visible unit converges to the annealed value `-(α / 2) log (1 - β²)` if and only if
`β² (1 + √α) ≤ 1`. -/
theorem tendsto_integral_bipartiteFreeEnergy_gaussianReal_iff {M : ℕ → ℕ} (hβ : β ^ 2 < 1)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => gaussianReal 0 1)
      ((β / √N) • Matrix.of x) ∂patternLaw[M N, N]) atTop
        (𝓝 (-(α / 2 * Real.log (1 - β ^ 2)))) ↔ β ^ 2 * (1 + √α) ≤ 1 := by
  simp only [bipartiteFreeEnergy_rademacherMeasure_gaussianReal]
  exact tendsto_integral_perceptronFreeEnergy_half_mul_sq_iff (sq_nonneg β) hβ hM

end SpinGlasses
