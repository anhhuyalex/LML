/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Square
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawExponentialMoment
import TauCeti.Probability.Moments.SubGaussian.LinearForms

/-!
# Patterns with sub-Gaussian entries and activation functions of quadratic growth

Let the patterns of the Ising perceptron have independent entries with mean `0` and variance `1`
which are sub-Gaussian with the parameter `v`. Then the field of one pattern is sub-Gaussian with
the same parameter, for every configuration. So the mean of `exp f` for this field is bounded if
`f y ≤ A + b y² / 2` with `v b < 1`, and the free energy per spin has the same limit as for Gaussian
patterns. For Gaussian entries and for random signs `v = 1`. At `v b = 1` the mean of `exp f` can be
infinite; an example is `f y = y² / 2` with Gaussian entries.

## Main results

* `SpinGlasses.hasSubgaussianMGF_patternField`: the field of one pattern is sub-Gaussian.
* `SpinGlasses.tendsto_perceptronFreeEnergy_of_hasSubgaussianMGF`,
  `SpinGlasses.tendsto_perceptronFreeEnergy_of_isBigO_sq`: the Parisi formula, with a weak lower
  bound for `f` and for `f` of quadratic growth.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 8.5: bounded activation
  functions and random signs.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace SpinGlasses

open scoped IsingPerturbation

/-- **The field of one pattern is sub-Gaussian** with the parameter `v`, for every configuration, if
the entries of the pattern are independent and sub-Gaussian with the parameter `v`. The entries may
have different laws. -/
theorem hasSubgaussianMGF_patternField {N : ℕ} {μ : Fin N → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {v : ℝ≥0} (hμ : ∀ i, HasSubgaussianMGF id v (μ i))
    (σ : Fin N → ℤˣ) :
    HasSubgaussianMGF (fun y => patternField[N, σ, y]) v (Measure.pi μ) := by
  have hind : iIndepFun (fun (i : Fin N) (y : Fin N → ℝ) => y i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ : Fin N => (id : ℝ → ℝ)) fun _ => aemeasurable_id
  have hsub := hind.hasSubgaussianMGF_dotProduct (K := fun _ => v) (fun i =>
    HasSubgaussianMGF.of_map (Y := fun y : Fin N → ℝ => y i) (X := id)
      (measurable_pi_apply i).aemeasurable
      (by simpa only [(measurePreserving_eval μ i).map_eq] using hμ i))
    fun i => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)
  have hσ (i : Fin N) : ‖(√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)‖₊ ^ 2 * v = (N : ℝ≥0)⁻¹ * v := by
    refine congrArg (· * v) (NNReal.eq ?_)
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsub
  exact (hsub.mono (by rw [← mul_assoc]; exact mul_le_of_le_one_left' mul_inv_le_one)).congr
    (ae_of_all _ fun y => dotProduct_comm _ _)

/-- **The Parisi formula for sub-Gaussian patterns and activations of quadratic growth.** The
entries of the patterns are independent, and the entry `i` of the pattern `a` has the law `μ N a i`
with variance `1`, which is sub-Gaussian with the parameter `v`; so its mean is `0`. The function
`f` is measurable, and continuous at almost every point for the Gaussian law. It satisfies
`f x ≤ A + b x² / 2` with `v b < 1`, and `|f|` is at most a multiple of `exp (s x²)` with
`2 v s < 1`. The second condition is a weak lower bound for `f`; it holds for every polynomial. If
`M N / N → α`, then the free energy per spin converges, in `L¹` and in mean, to the variational
value, which is the one for Gaussian patterns. -/
theorem tendsto_perceptronFreeEnergy_of_hasSubgaussianMGF {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ}
    [∀ N a i, IsProbabilityMeasure (μ N a i)] {f : ℝ → ℝ} {α : ℝ} {M : ℕ → ℕ} {v : ℝ≥0}
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i))
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {A b s : ℝ}
    (hb : v * b < 1) (hfb : ∀ x, f x ≤ A + b / 2 * x ^ 2)
    (hs : 2 * v * s < 1) (hfs : f =O[⊤] fun x => Real.exp (s * x ^ 2))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - perceptronParisiValue f α|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop
        (𝓝 (perceptronParisiValue f α)) := by
  obtain ⟨L, hL⟩ := Asymptotics.isBigO_top.1 hfs
  have hL' (x : ℝ) : |f x| ≤ |L| * Real.exp (s * x ^ 2) := by
    have h := hL x
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self L) (Real.exp_pos _).le)
  -- an exponent `p > 1` for both bounds
  obtain ⟨p, ⟨hpb, hps⟩, hp⟩ : ∃ p : ℝ, (2 * v * (p * (b / 2)) < 1 ∧ 2 * v * (p * s) < 1) ∧
      1 < p := by
    have h1 : Tendsto (fun p : ℝ => 2 * v * (p * (b / 2))) (𝓝 1) (𝓝 (v * b)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by ring)
    have h3 : Tendsto (fun p : ℝ => 2 * v * (p * s)) (𝓝 1) (𝓝 (2 * v * s)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by ring)
    exact (((h1.eventually_lt_const hb).and (h3.eventually_lt_const hs)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))).exists
  have hp0 : 0 < p := one_pos.trans hp
  refine tendsto_perceptronFreeEnergy_of_integral_exp_le
    (fun N a i => ((hμ N a i).integral_pow_abs_le 3 1).1)
    (fun N a i => by simpa using ((hμ N a i).integral_pow_abs_le 3 1).2)
    (fun N a i => (hμ N a i).integral_eq_zero) h2 hf hc hp hp
    (.of_forall fun N a σ =>
      ((hasSubgaussianMGF_patternField (hμ N a) σ).integrable_and_integral_le_of_le_mul_exp_sq
        (F := fun x => Real.exp (p * f patternField[N, σ, x]))
        (Measurable.aestronglyMeasurable (by fun_prop)) hpb (Real.exp_pos (p * A)).le
        (fun _ => (Real.exp_pos _).le) fun x => ?_).imp_right fun h => h.trans (le_max_left _ _))
    (.of_forall fun N a σ =>
      ((hasSubgaussianMGF_patternField (hμ N a) σ).integrable_and_integral_le_of_le_mul_exp_sq
        (F := fun x => |f patternField[N, σ, x]| ^ p)
        (Measurable.aestronglyMeasurable (by fun_prop)) hps (by positivity : 0 ≤ |L| ^ p)
        (fun _ => by positivity) fun x => ?_).imp_right fun h => h.trans (le_max_right _ _)) hM
  · rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (hfb patternField[N, σ, x]) hp0.le]
  · refine (Real.rpow_le_rpow (abs_nonneg _) (hL' _) hp0.le).trans_eq ?_
    rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf


/-- **The Parisi formula for sub-Gaussian patterns and a function `f` of quadratic growth.** The
patterns are as in `tendsto_perceptronFreeEnergy_of_hasSubgaussianMGF`. The function `f` is
measurable, and continuous at almost every point for the Gaussian law, `|f x|` is at most a multiple
of `1 + x²`, and `f x ≤ A + b x² / 2` with `v b < 1`. The number `b` may be negative. -/
theorem tendsto_perceptronFreeEnergy_of_isBigO_sq {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ}
    [∀ N a i, IsProbabilityMeasure (μ N a i)] {f : ℝ → ℝ} {α : ℝ} {M : ℕ → ℕ} {v : ℝ≥0}
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {A b : ℝ}
    (hb : v * b < 1) (hfb : ∀ x, f x ≤ A + b / 2 * x ^ 2) (hfO : f =O[⊤] fun x => 1 + x ^ 2)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - perceptronParisiValue f α|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop
        (𝓝 (perceptronParisiValue f α)) := by
  have hv : (0 : ℝ) ≤ v := v.coe_nonneg
  have hs : 0 < 1 / (4 * ((v : ℝ) + 1)) := by positivity
  refine tendsto_perceptronFreeEnergy_of_hasSubgaussianMGF (s := 1 / (4 * (v + 1))) hμ h2 hf hc hb
    hfb ?_ (hfO.trans (Asymptotics.isBigO_top.2 ⟨1 + (1 / (4 * ((v : ℝ) + 1)))⁻¹, fun x => ?_⟩)) hM
  · rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  · generalize 1 / (4 * ((v : ℝ) + 1)) = s at hs ⊢
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, add_mul,
      one_mul]
    refine add_le_add (Real.one_le_exp (by positivity)) ?_
    rw [← div_eq_inv_mul, le_div_iff₀' hs]
    linarith [Real.add_one_le_exp (s * x ^ 2)]

end SpinGlasses
