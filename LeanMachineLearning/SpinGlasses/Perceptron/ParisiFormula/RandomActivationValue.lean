/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.InfimumBelowOne
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula

/-!
# The variational value for patterns with random activation functions

Suppose that every pattern of the Ising perceptron has its own random activation function `f θ`,
where the types `θ` are independent with a common law `ν`. In the variational formula, the value
`V(q)` of the recursion is then replaced by its mean `∫ θ, V_{f θ}(q) ∂ν` over the types. The value
of this formula is `SpinGlasses.randomPerceptronParisiValue ν f α`. For a constant family `f` it is
the value `SpinGlasses.perceptronParisiValue f α` of the perceptron with one activation function.

## Main results

* `SpinGlasses.randomPerceptronParisiValue_const`: the case of one activation function.
* `SpinGlasses.randomPerceptronParisiValue_map`: the value depends only on the law of `f θ`.
* `SpinGlasses.iInf_isStepPath_lt_one_eq_random`,
  `SpinGlasses.randomPerceptronParisiValue_le_add_isingEntropy`: for uniformly bounded activation
  functions, the infimum over the paths with values less than `1`, and the bound by the functional
  at any monotone path.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 2.
* S. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Theorem 1.1: patterns
  with independent random Lipschitz activation functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ]

/-- **The variational value for patterns with random activation functions:** the infimum over step
paths `q` with values in `[0, 1]` of `α ∫ θ, V_{f θ}(q) ∂ν + S(q)`, where `ν` is the law of the type
`θ` of a pattern and `f θ` is the activation function of the type `θ`. -/
noncomputable def randomPerceptronParisiValue (ν : Measure Θ) (f : Θ → ℝ → ℝ) (α : ℝ) : ℝ :=
  isingParisiValue fun k ζ q => α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν

theorem randomPerceptronParisiValue_def (ν : Measure Θ) (f : Θ → ℝ → ℝ) (α : ℝ) :
    randomPerceptronParisiValue ν f α =
      isingParisiValue fun k ζ q => α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν := rfl

/-- **One activation function is the case of a constant family.** -/
theorem randomPerceptronParisiValue_const (ν : Measure Θ) [IsProbabilityMeasure ν] (f : ℝ → ℝ)
    (α : ℝ) : randomPerceptronParisiValue ν (fun _ => f) α = perceptronParisiValue f α := by
  simp only [randomPerceptronParisiValue_def, integral_const, probReal_univ, one_smul,
    perceptronParisiValue_def]

variable {ν : Measure Θ} {f : Θ → ℝ → ℝ} {C α : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- The variational value depends only on the law of the activation function: it does not change if
the type is a finite label `τ θ`, and the activation function depends only on the label. -/
theorem randomPerceptronParisiValue_map {T : Type*} [Countable T] [MeasurableSpace T]
    [MeasurableSingletonClass T] {τ : Θ → T} (hτ : Measurable τ) (g : T → ℝ → ℝ) (α : ℝ) :
    randomPerceptronParisiValue (ν.map τ) g α =
      randomPerceptronParisiValue ν (fun θ => g (τ θ)) α := by
  simp only [randomPerceptronParisiValue_def]
  congr! 5
  exact integral_map hτ.aemeasurable (measurable_of_countable _).aestronglyMeasurable

/-- A common bound of the activation functions is a bound of the mean value of every path. -/
theorem abs_integral_stepPathRecursion_le [IsProbabilityMeasure ν] (hf : ∀ θ, Measurable (f θ))
    (hC : ∀ θ x, |f θ x| ≤ C) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) :
    |∫ θ, stepPathRecursion (f θ) T k ζ q ∂ν| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun θ => stepPathRecursion (f θ) T k ζ q)
    (ae_of_all _ fun θ => abs_stepPathRecursion_le (hf θ) (hC θ) T k ζ q)

/-- **The variational value is finite** for uniformly bounded activation functions: it is equal to
the infimum in `[-∞, ∞]`. -/
theorem coe_randomPerceptronParisiValue [IsProbabilityMeasure ν] (hf : ∀ θ, Measurable (f θ))
    (hC : ∀ θ x, |f θ x| ≤ C) (hα : 0 ≤ α) :
    (randomPerceptronParisiValue ν f α : EReal) =
      ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
        ((α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν : ℝ) : EReal) +
          isingEntropy (stepPath k ζ q) :=
  coe_isingParisiValue (c := α * -C) fun k ζ q _ _ => mul_le_mul_of_nonneg_left
    (neg_le_of_abs_le (abs_integral_stepPathRecursion_le hf hC 1 k ζ q)) hα

/-- **A common bound of the activation functions** gives a bound of the variational value. -/
theorem abs_randomPerceptronParisiValue_le [IsProbabilityMeasure ν] (hf : ∀ θ, Measurable (f θ))
    (hC : ∀ θ x, |f θ x| ≤ C) (hα : 0 ≤ α) : |randomPerceptronParisiValue ν f α| ≤ α * C := by
  have hV (k : ℕ) (ζ q : ℕ → ℝ) := abs_le.1 (abs_integral_stepPathRecursion_le (ν := ν) hf hC 1 k ζ
      q)
  have h := isingParisiValue_mem_Icc (c := α * -C)
    (V := fun k ζ q => α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν)
    fun k ζ q _ _ => mul_le_mul_of_nonneg_left (hV k ζ q).1 hα
  rw [← randomPerceptronParisiValue_def, mul_neg] at h
  exact abs_le.2 ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (hV _ _ _).2 hα)⟩

/-- The value of a monotone path is a measurable function of the type. -/
theorem aestronglyMeasurable_monotonePathRecursion_left (hf : Measurable (Function.uncurry f))
    (hO : ∀ θ, f θ =O[⊤] fun x => 1 + |x|) {T : ℝ} {p : ℝ → ℝ} (hp : IsMonotonePath T p) :
    AEStronglyMeasurable (fun θ => monotonePathRecursion (f θ) T p) ν := by
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := hp.exists_seq_isStepPath
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun _ =>
    (measurable_stepPathRecursion_left hf _ _ _ _).aestronglyMeasurable) (ae_of_all _ fun θ =>
      tendsto_stepPathRecursion_monotonePathRecursion (hf.of_uncurry_left (x := θ)) (hO θ) hp
        (fun n => (hr n).1) (fun n => (hr n).2.1) hlr)

section Bounded

variable [IsFiniteMeasure ν] (hf : Measurable (Function.uncurry f)) (hC : ∀ θ x, |f θ x| ≤ C)
include hf hC

/-- The value of a path is an integrable function of the type. -/
theorem integrable_stepPathRecursion_left (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) :
    Integrable (fun θ => stepPathRecursion (f θ) T k ζ q) ν :=
  .of_bound (measurable_stepPathRecursion_left hf T k ζ q).aestronglyMeasurable C
    (ae_of_all _ fun θ => abs_stepPathRecursion_le hf.of_uncurry_left (hC θ) T k ζ q)

/-- **The mean value of step paths that converge in `L¹` to a monotone path** converges to the mean
value of the monotone path. -/
theorem tendsto_integral_stepPathRecursion_monotonePathRecursion {T : ℝ} {p : ℝ → ℝ}
    (hp : IsMonotonePath T p) {κ : ℕ → ℕ} {ζ q : ℕ → ℕ → ℝ}
    (hq : ∀ n, IsStepPath (κ n) (ζ n) (q n)) (hT : ∀ n, q n (κ n) ≤ T)
    (hlim : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |stepPath (κ n) (ζ n) (q n) u - p u|)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ θ, stepPathRecursion (f θ) T (κ n) (ζ n) (q n) ∂ν) atTop
      (𝓝 (∫ θ, monotonePathRecursion (f θ) T p ∂ν)) :=
  tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun _ => (measurable_stepPathRecursion_left hf _ _ _ _).aestronglyMeasurable)
    (integrable_const C)
    (fun _ => ae_of_all _ fun θ => abs_stepPathRecursion_le hf.of_uncurry_left (hC θ) _ _ _ _)
    (ae_of_all _ fun θ => tendsto_stepPathRecursion_monotonePathRecursion hf.of_uncurry_left
      (isBigO_one_add_abs_of_forall_abs_le (hC θ)) hp hq hT hlim)

/-- The value of a monotone path is an integrable function of the type. -/
theorem integrable_monotonePathRecursion_left {T : ℝ} {p : ℝ → ℝ} (hp : IsMonotonePath T p) :
    Integrable (fun θ => monotonePathRecursion (f θ) T p) ν :=
  .of_bound (aestronglyMeasurable_monotonePathRecursion_left hf
      (fun θ => isBigO_one_add_abs_of_forall_abs_le (hC θ)) hp) C
    (ae_of_all _ fun θ => abs_monotonePathRecursion_le hf.of_uncurry_left (hC θ) hp)

/-- **The infimum over step paths is the infimum over monotone paths,** for uniformly bounded
activation functions. -/
theorem iInf_isMonotonePath_eq_random (α : ℝ) :
    (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q),
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 q ∂ν : ℝ) : EReal) + isingEntropy q) =
    ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
      ((α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν : ℝ) : EReal) +
        isingEntropy (stepPath k ζ q) :=
  iInf_isMonotonePath_eq_of_tendsto (W := fun q => α * ∫ θ, monotonePathRecursion (f θ) 1 q ∂ν)
    (fun k ζ p hp hp1 => by
      simp only [monotonePathRecursion_stepPath hf.of_uncurry_left
        (isBigO_one_add_abs_of_forall_abs_le (hC _)) hp hp1])
    fun _ hq _ _ _ hp hp1 hlim =>
      (tendsto_integral_stepPathRecursion_monotonePathRecursion hf hC hq hp hp1 hlim).const_mul α

/-- **The infimum over step paths with the largest value less than `1`** for uniformly bounded
activation functions. -/
theorem iInf_isStepPath_lt_one_eq_random (α : ℝ) :
    (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
      ((α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν : ℝ) : EReal) +
        isingEntropy (stepPath k ζ q)) =
    ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
      ((α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν : ℝ) : EReal) +
        isingEntropy (stepPath k ζ q) :=
  iInf_isStepPath_lt_one_eq_of_tendsto fun _ _ _ h hq =>
    (tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (.of_forall fun _ => (measurable_stepPathRecursion_left hf _ _ _ _).aestronglyMeasurable)
      (.of_forall fun _ => ae_of_all _ fun θ =>
        abs_stepPathRecursion_le hf.of_uncurry_left (hC θ) _ _ _ _) (integrable_const C)
      (ae_of_all _ fun θ => tendsto_stepPathRecursion_const_mul hf.of_uncurry_left
        (isBigO_one_add_abs_of_forall_abs_le (hC θ)) h hq)).const_mul α

/-- **The tail order at the nodes** for the mean over the types: if a monotone path has
tail integrals at least those of a step path at the nodes of its partition, then the mean value at
the monotone path is at most the mean value at the step path. -/
theorem integral_monotonePathRecursion_le_of_forall_node {T : ℝ} (h : IsStepPath k ζ q)
    (hT : q k ≤ T) {p : ℝ → ℝ} (hp : IsMonotonePath T p)
    (hle : ∀ j ≤ k, ∫ u in ζ j..1, stepPath k ζ q u ≤ ∫ u in ζ j..1, p u) :
    ∫ θ, monotonePathRecursion (f θ) T p ∂ν ≤ ∫ θ, stepPathRecursion (f θ) T k ζ q ∂ν :=
  integral_mono (integrable_monotonePathRecursion_left hf hC hp)
    (integrable_stepPathRecursion_left hf hC T k ζ q) fun θ =>
      monotonePathRecursion_le_stepPathRecursion_of_forall_node hf.of_uncurry_left
        (isBigO_one_add_abs_of_forall_abs_le (hC θ)) h hT hp hle

end Bounded

/-- **The variational value is at most the value of the functional at any monotone path,** for
uniformly bounded activation functions. -/
theorem randomPerceptronParisiValue_le_add_isingEntropy [IsProbabilityMeasure ν]
    (hf : Measurable (Function.uncurry f)) (hC : ∀ θ x, |f θ x| ≤ C) (hα : 0 ≤ α) {p : ℝ → ℝ}
    (hp : IsMonotonePath 1 p) : (randomPerceptronParisiValue ν f α : EReal) ≤
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p := by
  rw [coe_randomPerceptronParisiValue (fun _ => hf.of_uncurry_left) hC hα,
    ← iInf_isMonotonePath_eq_random hf hC α]
  exact iInf₂_le p hp

end SpinGlasses
