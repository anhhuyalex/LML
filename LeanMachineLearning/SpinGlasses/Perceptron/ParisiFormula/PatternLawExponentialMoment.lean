/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.ExponentialLawLargeNumbers
import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialWeightedSum
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationPatternLaw

/-!
# Patterns with an exponential moment and activation functions of linear growth

Let the patterns of the Ising perceptron have independent entries with mean `0` and variance `1`.
Their laws may differ from site to site. If the entries have a common bound for an exponential
moment, then all exponential moments of the field of one pattern are bounded for large `N`,
uniformly in the configuration. So the Parisi formula holds for activation functions of linear
growth, and also for random activation functions `f θ` with `|f θ y| ≤ k θ + L |y|` and an
integrable `k`.

## Main results

* `SpinGlasses.tendsto_perceptronFreeEnergy_of_integral_exp_le`: the Parisi formula for one
  activation function `f`, if the means of `exp (p f)` and `|f| ^ r` for the field are bounded.
* `SpinGlasses.exists_eventually_forall_integral_exp_mul_abs_patternField_le`: the exponential
  moments of the field.
* `SpinGlasses.tendsto_isingPatternFreeEnergy_of_exp_moment`,
  `SpinGlasses.tendsto_perceptronFreeEnergy_of_exp_moment`: the Parisi formula for entries with an
  exponential moment, for random activation functions and for one activation function.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorems 8.3 and 8.5 (Gaussian
  patterns with integrable `f`, and patterns with random signs and bounded `f`).
* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Theorem 1.1: random
  Lipschitz activation functions and Gaussian patterns.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Function

namespace SpinGlasses

open scoped IsingPerturbation

variable {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)] {f : ℝ → ℝ}
  {α κ : ℝ} {M : ℕ → ℕ}

/-- **The Parisi formula for general patterns and unbounded activations.** The entries of the
patterns are independent, and the entry `i` of the pattern `a` has the law `μ N a i` with mean `0`,
variance `1` and third absolute moment at most `κ`. The function `f` is measurable and continuous at
almost every point for the Gaussian law. For one `p > 1`, one `r > 1` and all large `N`, the means
of `exp (p f)` and of `|f| ^ r` for the field of one pattern are at most `C`, for every
configuration. If `M N / N → α`, then the free energy per spin converges, in `L¹` and in mean, to
the variational value. The first bound controls the large values of `f`, and the second bound is
needed only for the negative part of `f`. -/
theorem tendsto_perceptronFreeEnergy_of_integral_exp_le
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {p r C : ℝ} (hp : 1 < p)
    (hr : 1 < r)
    (hC : ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      Integrable (fun x => Real.exp (p * f patternField[N, σ, x])) (Measure.pi (μ N a)) ∧
      ∫ x, Real.exp (p * f patternField[N, σ, x]) ∂(Measure.pi (μ N a)) ≤ C)
    (hr' : ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      Integrable (fun x => |f patternField[N, σ, x]| ^ r) (Measure.pi (μ N a)) ∧
      ∫ x, |f patternField[N, σ, x]| ^ r ∂(Measure.pi (μ N a)) ≤ C)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - perceptronParisiValue f α|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop
        (𝓝 (perceptronParisiValue f α)) := by
  have h := tendsto_isingPatternFreeEnergy_of_integral_exp_le (ν := Measure.dirac ())
    (f := fun _ => f) (k := fun _ => 0) (u := f) (w := fun y => |f y|) h3 hκ h1 h2
    (hf.comp measurable_snd) (integrable_const 0) hf (by fun_prop) hc (hc.mono fun _ h => h.abs)
    hp hr (.of_forall fun _ y => (zero_add (f y)).ge) (.of_forall fun _ y => (zero_add |f y|).ge)
    hC (by simpa only [abs_abs] using hr') (.of_forall fun _ => hc) hM
  exact tendsto_perceptronFreeEnergy_of_const hf h

/-- **Exponential moments of the field of one pattern.** Let the entries have mean `0` and `𝔼 exp (θ
|x|) ≤ κ` for one `θ > 0`. Then for every `t ≥ 0` there is a `C` that bounds `𝔼 exp (t |u|)` for the
field `u` of every configuration, for all large `N`. -/
theorem exists_eventually_forall_integral_exp_mul_abs_patternField_le {θ : ℝ} (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (μ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    ∃ C, ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      Integrable (fun x => Real.exp (t * |patternField[N, σ, x]|)) (Measure.pi (μ N a)) ∧
        ∫ x, Real.exp (t * |patternField[N, σ, x]|) ∂(Measure.pi (μ N a)) ≤ C := by
  obtain ⟨V, hsub⟩ : ∃ V, ∀ N a i, HasSubexponentialMGF (fun x => x) V (2 / θ) (μ N a i) := by
    refine ⟨8 * κ ^ 2 / θ ^ 2, fun N a i => ?_⟩
    simpa only [id, h1, sub_zero] using hasSubexponentialMGF_sub_integral_of_integral_exp_le
      (X := id) (μ := μ N a i) (c := 0) aemeasurable_id hθ (by simpa using he N a i)
      (by simpa using hκ N a i)
  refine ⟨2 * Real.exp (V * t ^ 2 / 2), ?_⟩
  have hsqrt : Tendsto (fun N : ℕ => (√(N : ℝ))⁻¹ * (2 / θ) * t) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (2 / θ) |>.mul_const t
  filter_upwards [hsqrt.eventually (gt_mem_nhds one_pos), eventually_ne_atTop 0] with N hN hN0 a σ
  have hσ (i : Fin N) : |(√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)| = (√(N : ℝ))⁻¹ := by
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  have hx (i : Fin N) : HasSubexponentialMGF (fun x : Fin N → ℝ => x i) V (2 / θ)
      (Measure.pi (μ N a)) :=
    .of_map (X := fun x => x) (measurable_pi_apply i).aemeasurable (by
      rw [(measurePreserving_eval (μ N a) i).map_eq]; exact hsub N a i)
  have h4 := HasSubexponentialMGF.fun_sum_mul_of_iIndepFun (V := fun _ => V)
    (iIndepFun_pi (μ := μ N a) (X := fun _ x => x) fun _ => aemeasurable_id)
    (by positivity) hx fun i => (hσ i).le
  have hsum : ∑ i : Fin N, ((√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ^ 2 * V = V := by
    simp only [← sq_abs (_ * ((σ _ : ℤ) : ℝ)), hσ, inv_pow, Real.sq_sqrt N.cast_nonneg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hsum] at h4
  exact h4.integral_exp_mul_abs_le (by rw [abs_of_nonneg ht]; exact hN.le)

/-- **The Parisi formula for random activation functions of linear growth and patterns of a general
law.** The entries of the patterns are independent, and the entry `i` of the pattern `a` has the law
`μ N a i` with mean `0`, variance `1` and `𝔼 exp (t |x|) ≤ κ` for one `t > 0`. Every pattern has an
independent type `θ` with the law `ν` and the activation function `f θ`. The family `f` is jointly
measurable, and for almost every `θ` the function `f θ` is continuous at almost every point for the
Gaussian law, and `|f θ y| ≤ k θ + L |y|` for all `y`, where `k` is integrable. If `M N / N → α`
with `α ≥ 0`, then the free energy per spin converges, in `L¹` and in mean, to the variational
value, which is the one for Gaussian patterns. -/
theorem tendsto_isingPatternFreeEnergy_of_exp_moment {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ} {k : Θ → ℝ} {L t : ℝ} (ht : 0 < t)
    (he : ∀ N a i, Integrable (fun x => Real.exp (t * |x|)) (μ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (t * |x|) ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hf : Measurable (uncurry f)) (hk : Integrable k ν)
    (hfk : ∀ᵐ θ ∂ν, ∀ y, |f θ y| ≤ k θ + L * |y|)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop
          (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
      ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop
        (𝓝 (randomPerceptronParisiValue ν f α)) := by
  obtain ⟨C, hC⟩ := exists_eventually_forall_integral_exp_mul_abs_patternField_le ht he hκ h1
    (t := 2 * |L|) (by positivity)
  have hle (y : ℝ) : |(|L| * |y|)| ^ (2 : ℝ) ≤ Real.exp (2 * |L| * |y|) := by
    have h := (lt_add_one (|L| * |y|)).le.trans (Real.add_one_le_exp (|L| * |y|))
    calc |(|L| * |y|)| ^ (2 : ℝ) = (|L| * |y|) * (|L| * |y|) := by
          rw [abs_of_nonneg (by positivity), Real.rpow_two, sq]
      _ ≤ Real.exp (|L| * |y|) * Real.exp (|L| * |y|) := by gcongr
      _ = Real.exp (2 * |L| * |y|) := by rw [← Real.exp_add, ← two_mul, mul_assoc]
  have hfL : ∀ᵐ θ ∂ν, ∀ y, |f θ y| ≤ k θ + |L| * |y| := hfk.mono fun θ h y =>
    (h y).trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg y)) _)
  refine tendsto_isingPatternFreeEnergy_of_integral_exp_le (u := fun y => |L| * |y|)
    (w := fun y => |L| * |y|) (C := C)
    (fun N a i => integrable_pow_of_integrable_exp_mul (ae_of_all _ abs_nonneg) ht (he N a i) 3)
    (fun N a i => (integral_pow_le_factorial_div_pow_mul_integral_exp (ae_of_all _ abs_nonneg) ht
      (he N a i) 3).trans (mul_le_mul_of_nonneg_left (hκ N a i) (by positivity))) h1 h2 hf hk
    (by fun_prop) (by fun_prop) (.of_forall fun _ => by fun_prop) (.of_forall fun _ => by fun_prop)
    one_lt_two one_lt_two (hfL.mono fun θ h y => le_of_abs_le (h y)) hfL
    (by simpa only [mul_assoc] using hC) (hC.mono fun N hN a σ => ?_) hc hM
  have hi := (hN a σ).1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (by positivity)).trans_le (hle patternField[N, σ, x]))
  exact ⟨hi, (integral_mono hi (hN a σ).1 fun x => hle _).trans (hN a σ).2⟩

/-- **The Parisi formula for patterns with an exponential moment.** The entries of the patterns are
independent, and the entry `i` of the pattern `a` has the law `μ N a i` with mean `0`, variance `1`
and `𝔼 exp (θ |x|) ≤ κ` for one `θ > 0`. The function `f` is measurable, has linear growth, and is
continuous at almost every point for the Gaussian law. If `M N / N → α`, then the free energy per
spin converges, in `L¹` and in mean, to the variational value. It is the same value as for Gaussian
patterns. -/
theorem tendsto_perceptronFreeEnergy_of_exp_moment {θ : ℝ} (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (μ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - perceptronParisiValue f α|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop
        (𝓝 (perceptronParisiValue f α)) := by
  obtain ⟨L, hL⟩ := Asymptotics.isBigO_top.1 hfO
  have hle (y : ℝ) : |f y| ≤ L + L * |y| := by
    have h := hL y
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_add, mul_one] at h
  have h := tendsto_isingPatternFreeEnergy_of_exp_moment (ν := Measure.dirac ()) (f := fun _ => f)
    (k := fun _ => L) hθ he hκ h1 h2 (hf.comp measurable_snd) (integrable_const L)
    (.of_forall fun _ => hle) (.of_forall fun _ => hc) hM
  exact tendsto_perceptronFreeEnergy_of_const hf h

end SpinGlasses
