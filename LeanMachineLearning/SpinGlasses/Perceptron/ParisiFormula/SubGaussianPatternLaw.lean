/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Square
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationPatternLaw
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
* `SpinGlasses.tendsto_isingPatternFreeEnergy_of_hasSubgaussianMGF`,
  `SpinGlasses.tendsto_isingPatternFreeEnergy_of_abs_le_sq`: the Parisi formula for random
  activation functions.
* `SpinGlasses.tendsto_perceptronFreeEnergy_of_hasSubgaussianMGF`,
  `SpinGlasses.tendsto_perceptronFreeEnergy_of_isBigO_sq`: the Parisi formula for one
  activation function `f`, with a weak lower bound for `f` and for `f` of quadratic growth.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 8.5: bounded activation
  functions and random signs.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Function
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

variable {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)] {f : ℝ → ℝ}
  {α : ℝ} {M : ℕ → ℕ} {v : ℝ≥0}

/-- **The Parisi formula for sub-Gaussian patterns and random activations of quadratic growth.** The
entries of the patterns are independent, and the entry `i` of the pattern `a` has the law `μ N a i`
with variance `1`, which is sub-Gaussian with the parameter `v`; so its mean is `0`. Every pattern
has an independent type `θ` with the law `ν` and the activation function `f θ`. The family `f` is
jointly measurable, and for almost every `θ` the function `f θ` is continuous at almost every point
for the Gaussian law. It satisfies `f θ y ≤ k θ + b y² / 2` with `v b < 1` and
`|f θ y| ≤ k θ + L exp (s y²)` with `2 v s < 1`, where `k` is integrable. If `M N / N → α`, then the
free energy per spin converges, in `L¹` and in mean, to the variational value, which is the one for
Gaussian patterns. -/
theorem tendsto_isingPatternFreeEnergy_of_hasSubgaussianMGF {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ} {k : Θ → ℝ}
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable (uncurry f)) (hk : Integrable k ν)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x) {b s L : ℝ} (hb : v * b < 1)
    (hfb : ∀ᵐ θ ∂ν, ∀ y, f θ y ≤ k θ + b / 2 * y ^ 2) (hs : 2 * v * s < 1)
    (hfs : ∀ᵐ θ ∂ν, ∀ y, |f θ y| ≤ k θ + L * Real.exp (s * y ^ 2))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
      ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop
        (𝓝 (randomPerceptronParisiValue ν f α)) := by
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
  refine tendsto_isingPatternFreeEnergy_of_integral_exp_le (u := fun y => b / 2 * y ^ 2)
    (w := fun y => L * Real.exp (s * y ^ 2))
    (fun N a i => ((hμ N a i).integral_pow_abs_le 3 1).1)
    (fun N a i => by simpa using ((hμ N a i).integral_pow_abs_le 3 1).2)
    (fun N a i => (hμ N a i).integral_eq_zero) h2 hf hk (by fun_prop) (by fun_prop)
    (.of_forall fun _ => by fun_prop) (.of_forall fun _ => by fun_prop) hp hp hfb hfs
    (.of_forall fun N a σ =>
      ((hasSubgaussianMGF_patternField (hμ N a) σ).integrable_and_integral_le_of_le_mul_exp_sq
        (F := fun x => Real.exp (p * (b / 2 * patternField[N, σ, x] ^ 2)))
        (Measurable.aestronglyMeasurable (by fun_prop)) hpb zero_le_one
        (fun _ => (Real.exp_pos _).le) fun x => ?_).imp_right fun h => h.trans (le_max_left _ _))
    (.of_forall fun N a σ =>
      ((hasSubgaussianMGF_patternField (hμ N a) σ).integrable_and_integral_le_of_le_mul_exp_sq
        (F := fun x => |L * Real.exp (s * patternField[N, σ, x] ^ 2)| ^ p)
        (Measurable.aestronglyMeasurable (by fun_prop)) hps (by positivity : 0 ≤ |L| ^ p)
        (fun _ => by positivity) fun x => ?_).imp_right fun h => h.trans (le_max_right _ _)) hc hM
  · rw [one_mul, mul_assoc]
  · rw [abs_mul, Real.abs_exp, Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
    rfl

/-- **The Parisi formula for sub-Gaussian patterns and activations of quadratic growth.** The
entries of the patterns are independent, and the entry `i` of the pattern `a` has the law `μ N a i`
with variance `1`, which is sub-Gaussian with the parameter `v`; so its mean is `0`. The function
`f` is measurable, and continuous at almost every point for the Gaussian law. It satisfies
`f x ≤ A + b x² / 2` with `v b < 1`, and `|f|` is at most a multiple of `exp (s x²)` with
`2 v s < 1`. The second condition is a weak lower bound for `f`; it holds for every polynomial. If
`M N / N → α`, then the free energy per spin converges, in `L¹` and in mean, to the variational
value, which is the one for Gaussian patterns. -/
theorem tendsto_perceptronFreeEnergy_of_hasSubgaussianMGF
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
  have h := tendsto_isingPatternFreeEnergy_of_hasSubgaussianMGF (ν := Measure.dirac ())
    (f := fun _ => f) (k := fun _ => |A|) (L := L) hμ h2 (hf.comp measurable_snd)
    (integrable_const _) (.of_forall fun _ => hc) hb
    (.of_forall fun _ y => (hfb y).trans (add_le_add_left (le_abs_self A) _)) hs
    (.of_forall fun _ y => ?_) hM
  · exact tendsto_perceptronFreeEnergy_of_const hf h
  · have h := hL y
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at h
    exact h.trans (le_add_of_nonneg_left (abs_nonneg A))

/-- **The Parisi formula for sub-Gaussian patterns and random activations with a quadratic bound.**
The patterns and the types are as in `tendsto_isingPatternFreeEnergy_of_hasSubgaussianMGF`. For
almost every `θ` the function `f θ` satisfies `f θ y ≤ k θ + b y² / 2` with `v b < 1` and
`|f θ y| ≤ k θ + L y²`, where `k` is integrable. The number `b` may be negative. -/
theorem tendsto_isingPatternFreeEnergy_of_abs_le_sq {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ} {k : Θ → ℝ}
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable (uncurry f)) (hk : Integrable k ν)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x) {b L : ℝ} (hb : v * b < 1)
    (hfb : ∀ᵐ θ ∂ν, ∀ y, f θ y ≤ k θ + b / 2 * y ^ 2)
    (hfL : ∀ᵐ θ ∂ν, ∀ y, |f θ y| ≤ k θ + L * y ^ 2)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
      ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop
        (𝓝 (randomPerceptronParisiValue ν f α)) := by
  have hs : 0 < 1 / (4 * ((v : ℝ) + 1)) := by positivity
  have hs' : 2 * (v : ℝ) * (1 / (4 * (v + 1))) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith [v.coe_nonneg]
  generalize 1 / (4 * ((v : ℝ) + 1)) = s at hs hs'
  refine tendsto_isingPatternFreeEnergy_of_hasSubgaussianMGF (L := |L| * s⁻¹) hμ h2 hf hk hc hb hfb
    hs' (hfL.mono fun θ h y => (h y).trans (add_le_add_right ?_ _)) hM
  have h3 : y ^ 2 ≤ s⁻¹ * Real.exp (s * y ^ 2) := by
    rw [← div_eq_inv_mul, le_div_iff₀' hs]
    linarith [Real.add_one_le_exp (s * y ^ 2)]
  calc L * y ^ 2 ≤ |L| * (s⁻¹ * Real.exp (s * y ^ 2)) := by
        gcongr
        exact le_abs_self L
    _ = |L| * s⁻¹ * Real.exp (s * y ^ 2) := (mul_assoc _ _ _).symm

/-- **The Parisi formula for sub-Gaussian patterns and a function `f` of quadratic growth.** The
patterns are as in `tendsto_perceptronFreeEnergy_of_hasSubgaussianMGF`. The function `f` is
measurable, and continuous at almost every point for the Gaussian law, `|f x|` is at most a multiple
of `1 + x²`, and `f x ≤ A + b x² / 2` with `v b < 1`. The number `b` may be negative. -/
theorem tendsto_perceptronFreeEnergy_of_isBigO_sq
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {A b : ℝ}
    (hb : v * b < 1) (hfb : ∀ x, f x ≤ A + b / 2 * x ^ 2) (hfO : f =O[⊤] fun x => 1 + x ^ 2)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - perceptronParisiValue f α|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop
        (𝓝 (perceptronParisiValue f α)) := by
  obtain ⟨L, hL⟩ := Asymptotics.isBigO_top.1 hfO
  have h := tendsto_isingPatternFreeEnergy_of_abs_le_sq (ν := Measure.dirac ()) (f := fun _ => f)
    (k := fun _ => max A L) (L := L) hμ h2 (hf.comp measurable_snd) (integrable_const _)
    (.of_forall fun _ => hc) hb
    (.of_forall fun _ y => (hfb y).trans (add_le_add_left (le_max_left A L) _))
    (.of_forall fun _ y => ?_) hM
  · exact tendsto_perceptronFreeEnergy_of_const hf h
  · have h := hL y
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_add, mul_one] at h
    exact h.trans (add_le_add_left (le_max_right A L) _)

end SpinGlasses
