/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ParameterSelection
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.PoissonCloudLogPartition
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedIncrement
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedIndependentTerms
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathApproximation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula

/-!
# The free energy of the Ising perceptron with finitely many spins

The Ising perceptron has the spins `σ` in `{-1, 1}^N` and `M` patterns `x a` in `ℝ^N`. Its free
energy is `F = log 2^{-N} ∑ σ, exp (∑ a, f (N^{-1/2} σ · x a))`
(`SpinGlasses.perceptronFreeEnergy`). The patterns are independent standard Gaussian vectors. This
file has the estimates for fixed `N` and `M` that do not use any information on the Gibbs measure.

## Main results

* `SpinGlasses.integral_perceptronFreeEnergy_mem_Icc`: `M 𝔼 f(G) ≤ 𝔼 F ≤ M log 𝔼 exp f(G)`.
* `SpinGlasses.abs_perceptronFreeEnergy_succ_sub_le`: one more pattern changes `F` by at most
  `sup |f|`.
* `SpinGlasses.abs_integral_poissonMeasure_perceptronFreeEnergy_sub_le`: with a Poisson number of
  patterns of mean `r`, the mean free energy is within `sup |f| (√r + |r - m|)` of the mean free
  energy with `m` patterns, for patterns with any joint law.
* `SpinGlasses.hasDerivAt_integral_poissonMeasure_perceptronFreeEnergy`: its derivative in `r` is
  the mean increment from one more pattern.
* `SpinGlasses.variance_perceptronFreeEnergy_le`: `Var F ≤ M 𝔼 exp |f(G)|`. The function `f` need
  not be bounded. With `M = O(N)`, the variance of `F / N` is `O(1 / N)`.
* `SpinGlasses.exists_contDiff_forall_abs_perceptronFreeEnergy_sub_le`: for every measurable `f` of
  linear growth and every `ε > 0` there is one smooth function `g` with compact support such that
  the mean free energies differ by at most `ε M` for all `N` and `M`, and such that the values of
  the variational formula differ by at most `α ε` for all `α ≥ 0`.
* `SpinGlasses.exists_parameters_forall_isGhirlandaGuerraOverlapLaw_perceptron`: the perturbed
  perceptron has parameters for which every weak limit of the laws of the overlap array satisfies
  the Ghirlanda–Guerra identities, for every measurable `f` with `𝔼 exp |f(G)| < ∞`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Eq. (2.1), Sections 4, 5.2
  and 8.1, Lemma 5.3.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped Matrix ContDiff

namespace SpinGlasses

open scoped IsingPerturbation

/-- The standard Gaussian law of `M` patterns in `ℝ^N`. -/
scoped notation "patternLaw[" M ", " N "]" =>
  Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1

/-- The field `N^{-1/2} σ · x` of a pattern `x` at the configuration `σ`. -/
scoped notation "patternField[" N ", " σ ", " x "]" =>
  (fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ x

/-- **The free energy of the Ising perceptron** with the activation function `f` and the patterns
`x a`: `log 2^{-N} ∑ σ, exp (∑ a, f (N^{-1/2} σ · x a))`. The pressure of the paper is this number
divided by `N`. -/
noncomputable def perceptronFreeEnergy (f : ℝ → ℝ) {N M : ℕ} (x : Fin M → Fin N → ℝ) : ℝ :=
  Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, f patternField[N, σ, x a]))

variable {f g : ℝ → ℝ} {N M : ℕ} {α ε : ℝ}

theorem perceptronFreeEnergy_def (f : ℝ → ℝ) (x : Fin M → Fin N → ℝ) : perceptronFreeEnergy f x =
    Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, f patternField[N, σ, x a])) := rfl

/-- The free energy with the weight `2^{-N}` as part of the energy. -/
theorem perceptronFreeEnergy_eq_log_sum_exp (f : ℝ → ℝ) (x : Fin M → Fin N → ℝ) :
    perceptronFreeEnergy f x = Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp (-Real.log (2 ^ N) + ∑ a, f patternField[N, σ, x a])) := by
  simp only [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2 ^ N),
    ← Finset.mul_sum]
  exact perceptronFreeEnergy_def f x

/-- The pressure for the sum over the spins is the free energy for the uniform mean plus
`N log 2`. -/
theorem log_sum_exp_eq_perceptronFreeEnergy_add {N M : ℕ} (f : ℝ → ℝ) (x : Fin M → Fin N → ℝ) :
    Real.log (∑ σ : Fin N → ℤˣ, Real.exp (∑ a, f ((√(N : ℝ))⁻¹ * ∑ i, x a i * ((σ i : ℤ) : ℝ)))) =
      perceptronFreeEnergy f x + N * Real.log 2 := by
  have h (σ : Fin N → ℤˣ) (a : Fin M) :
      (√(N : ℝ))⁻¹ * ∑ i, x a i * ((σ i : ℤ) : ℝ) = patternField[N, σ, x a] := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h]
  rw [perceptronFreeEnergy_def, Real.log_mul (by positivity)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne', Real.log_inv,
    Real.log_pow]
  ring

/-- The field of a standard Gaussian pattern is a standard Gaussian variable. -/
theorem measurePreserving_patternField (hN : N ≠ 0) (σ : Fin N → ℤˣ) :
    MeasurePreserving (fun x : Fin N → ℝ => patternField[N, σ, x])
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, map_dotProduct_pi_gaussianReal_of_dotProduct_self ?_⟩
  have h : ∀ i, (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ) * ((√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) = (N : ℝ)⁻¹ :=
    fun i => by
      have h1 : ((σ i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) = 1 := by
        rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
      rw [mul_mul_mul_comm, h1, mul_one, ← mul_inv, Real.mul_self_sqrt N.cast_nonneg]
  simp [dotProduct, h, hN]

/-- The mean of a function of the field of a standard Gaussian pattern. -/
theorem integral_comp_patternField (hN : N ≠ 0) {F : ℝ → ℝ}
    (hF : AEStronglyMeasurable F (gaussianReal 0 1)) (σ : Fin N → ℤˣ) :
    ∫ x, F patternField[N, σ, x] ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) =
      ∫ y, F y ∂gaussianReal 0 1 :=
  (measurePreserving_patternField hN σ).integral_comp_of_aestronglyMeasurable hF

/-- A function that is integrable for the Gaussian law is integrable along the field of a pattern.
-/
theorem integrable_comp_patternField (hN : N ≠ 0) {F : ℝ → ℝ}
    (hF : Integrable F (gaussianReal 0 1)) (σ : Fin N → ℤˣ) :
    Integrable (fun x => F patternField[N, σ, x]) (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
  (measurePreserving_patternField hN σ).integrable_comp_of_integrable hF

/-- The number `log ∑ exp h` for the weights `2^{-N}` is `0`. -/
private theorem log_sum_exp_neg_log_two_pow (N : ℕ) :
    Real.log (∑ _σ : Fin N → ℤˣ, Real.exp (-Real.log (2 ^ N))) = 0 := by
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  simp

/-- **The mean free energy lies between the mean and the annealed value**:
`M 𝔼 f(G) ≤ 𝔼 F ≤ M log 𝔼 exp f(G)`. -/
theorem integral_perceptronFreeEnergy_mem_Icc (hN : N ≠ 0) (hf : Integrable f (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (M : ℕ) :
    ∫ x, perceptronFreeEnergy f x ∂patternLaw[M, N] ∈
      Set.Icc (M * ∫ y, f y ∂gaussianReal 0 1)
        (M * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1)) := by
  have h := integral_log_sum_exp_mem_Icc (S := Fin N → ℤˣ)
    (μ := fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (g := fun _ σ x => f patternField[N, σ, x])
    (fun _ => integrable_comp_patternField hN hf)
    (fun _ => integrable_comp_patternField hN hfe)
    (fun _ => integral_comp_patternField hN hf.aestronglyMeasurable)
    (fun _ => integral_comp_patternField hN hfe.aestronglyMeasurable) fun _ => -Real.log (2 ^ N)
  simp only [← perceptronFreeEnergy_eq_log_sum_exp, log_sum_exp_neg_log_two_pow, zero_add] at h
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- The free energy is a measurable function of the patterns. -/
@[fun_prop]
theorem measurable_perceptronFreeEnergy (hf : Measurable f) :
    Measurable fun x : Fin M → Fin N → ℝ => perceptronFreeEnergy f x := by
  simp only [perceptronFreeEnergy_def]
  fun_prop

/-- The free energy of the first `M` patterns of a sequence of independent patterns has the same
mean as the free energy of `M` independent patterns. -/
theorem integral_perceptronFreeEnergy_infinitePi (M : ℕ) (hf : Measurable f) :
    ∫ x, perceptronFreeEnergy f (fun a : Fin M => x a)
        ∂(Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1) =
      ∫ x, perceptronFreeEnergy f x ∂patternLaw[M, N] :=
  (Measure.measurePreserving_restrict_infinitePi (Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (Fin.val_injective (n := M))).integral_comp_of_aestronglyMeasurable
      (g := fun x => perceptronFreeEnergy f x)
      (measurable_perceptronFreeEnergy hf).aestronglyMeasurable

/-- The energy of the patterns is integrable. -/
theorem integrable_sum_comp_patternField (M : ℕ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (σ : Fin N → ℤˣ) :
    Integrable (fun x : Fin M → Fin N → ℝ => ∑ a, f patternField[N, σ, x a]) patternLaw[M, N] :=
  integrable_finsetSum _ fun a _ => .of_bound (hf.comp (by fun_prop)).aestronglyMeasurable B
    (ae_of_all _ fun x => hB _)

/-- The mean free energy without the weight `2^{-N}`. -/
theorem integral_perceptronFreeEnergy_eq (M : ℕ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : ∫ x, perceptronFreeEnergy f x ∂patternLaw[M, N] =
      ∫ x, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (∑ a, f patternField[N, σ, x a]))
        ∂patternLaw[M, N] - N * Real.log 2 := by
  have hZ (x : Fin M → Fin N → ℝ) :
      ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, f patternField[N, σ, x a]) ≠ 0 :=
    (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  simp only [perceptronFreeEnergy_def, Real.log_mul (by positivity : ((2 : ℝ) ^ N)⁻¹ ≠ 0) (hZ _),
    Real.log_inv, Real.log_pow]
  rw [integral_add (integrable_const _) (integrable_log_sum_exp
    (integrable_sum_comp_patternField M hf hB)), integral_const, probReal_univ, one_smul]
  ring

/-- **The variance of the free energy** is at most `M 𝔼 exp |f(G)|`. With `M = O(N)` patterns, the
pressure `F / N` has a variance of the order `1 / N`, so it is close to its mean. -/
theorem variance_perceptronFreeEnergy_le (hN : N ≠ 0) (hf : Measurable f)
    (hfe : Integrable (fun y => Real.exp |f y|) (gaussianReal 0 1)) (M : ℕ) :
    MemLp (fun x => perceptronFreeEnergy f x) 2 patternLaw[M, N] ∧
      Var[fun x => perceptronFreeEnergy f x; patternLaw[M, N]] ≤
        M * ∫ y, Real.exp |f y| ∂gaussianReal 0 1 := by
  obtain ⟨h1, h2⟩ := integral_sq_log_sum_exp_sub_le (S := Fin N → ℤˣ)
    (μ := fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (g := fun _ σ x => f patternField[N, σ, x]) (fun _ σ => hf.comp (by fun_prop))
    (fun _ => integrable_comp_patternField hN hfe)
    (C := fun _ => ∫ y, Real.exp |f y| ∂gaussianReal 0 1) (fun _ σ =>
      (integral_comp_patternField hN hfe.aestronglyMeasurable σ).le)
    (fun _ => -Real.log (2 ^ N)) (φ := fun x => perceptronFreeEnergy f x)
    (perceptronFreeEnergy_eq_log_sum_exp f)
  refine ⟨h1, ?_⟩
  rw [variance_eq_integral h1.aestronglyMeasurable.aemeasurable]
  simpa using h2

/-! ### The number of patterns -/

/-- **One more pattern changes the free energy by at most `sup |f|`.** -/
theorem abs_perceptronFreeEnergy_succ_sub_le {C : ℝ} (hC : ∀ y, |f y| ≤ C) {n : ℕ}
    (x : Fin (n + 1) → Fin N → ℝ) :
    |perceptronFreeEnergy f x - perceptronFreeEnergy f (fun a : Fin n => x a.castSucc)| ≤ C := by
  simp only [perceptronFreeEnergy_eq_log_sum_exp, Fin.sum_univ_castSucc]
  have := abs_log_sum_exp_sub_le_of_forall
    (fun σ : Fin N → ℤˣ => -Real.log (2 ^ N) + ∑ a : Fin n,
      f patternField[N, σ, x a.castSucc])
    (fun σ => f patternField[N, σ, x (Fin.last n)])
    (fun _ => 0) (fun σ => by simpa using hC _)
  convert this using 6
  · ring
  · rw [zero_add]

section PoissonNumberOfPatterns

open scoped NNReal

variable {Ξ : Type*} [MeasurableSpace Ξ]

omit [MeasurableSpace Ξ] in
/-- The free energy of the first `n` patterns of a sequence, with the sum over the patterns written
over `range n`. This is the form of the general results on a Poisson number of terms in
`PoissonCloudLogPartition.lean`, with the base energy `-log 2^N`. -/
theorem perceptronFreeEnergy_eq_log_sum_exp_sum_range (f : ℝ → ℝ) (n : ℕ)
    (x : ℕ → Ξ → Fin N → ℝ) (ξ : Ξ) :
    perceptronFreeEnergy f (fun a : Fin n => x a ξ) = Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp (-Real.log (2 ^ N) + ∑ j ∈ Finset.range n, f patternField[N, σ, x j ξ])) := by
  rw [perceptronFreeEnergy_eq_log_sum_exp]
  refine congrArg Real.log (Finset.sum_congr rfl fun σ _ => ?_)
  rw [Fin.sum_univ_eq_sum_range (fun j => f patternField[N, σ, x j ξ]) n]

variable (P : Measure Ξ) [IsProbabilityMeasure P] {x : ℕ → Ξ → Fin N → ℝ}

/-- **A Poisson number of patterns** (OpenAI, Section 5.2). For patterns `x j` with any joint law
and `|f| ≤ C`, the mean free energy with a Poisson number of patterns with mean `r` is within
`C (√r + |r - m|)` of the mean free energy with `m` patterns. With `r = α N` and `m = ⌊α N⌋`, the
pressures differ by `O(N^{-1/2})`. -/
theorem abs_integral_poissonMeasure_perceptronFreeEnergy_sub_le (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) (hx : ∀ j, Measurable (x j)) (r : ℝ≥0) (m : ℕ) :
    |∫ n, ∫ ξ, perceptronFreeEnergy f (fun a : Fin n => x a ξ) ∂P ∂poissonMeasure r -
        ∫ ξ, perceptronFreeEnergy f (fun a : Fin m => x a ξ) ∂P| ≤
      C * (√r + |(r : ℝ) - m|) := by
  simp only [perceptronFreeEnergy_eq_log_sum_exp_sum_range]
  exact abs_integral_poissonMeasure_log_sum_exp_add_sum_range_sub_le P
    (fun _ => aemeasurable_const) (fun j σ => (hf.comp ((continuous_const.dotProduct
      continuous_id).measurable.comp (hx j))).aemeasurable) (integrable_const _) (fun _ _ _ => hC _)
    r m

/-- **The Poissonization error per spin** (OpenAI, proof of Proposition 5.1). With `N > 0` spins,
replacing the `M` patterns by a Poisson number of patterns of mean `N α` changes the mean free
energy per spin by at most `C (√α / √N + |α - M / N|)`. -/
theorem abs_inv_mul_integral_poissonMeasure_perceptronFreeEnergy_sub_le (hN : N ≠ 0)
    (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C) (hx : ∀ j, Measurable (x j))
    (hα : 0 ≤ α) (M : ℕ) :
    |(N : ℝ)⁻¹ * (∫ ξ, perceptronFreeEnergy f (fun a : Fin M => x a ξ) ∂P -
        ∫ n, ∫ ξ, perceptronFreeEnergy f (fun a : Fin n => x a ξ) ∂P
          ∂poissonMeasure ((N : ℝ) * α).toNNReal)| ≤
      C * (√α / √N + |α - (M : ℝ) / N|) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hcp := abs_integral_poissonMeasure_perceptronFreeEnergy_sub_le P hf hC hx
    ((N : ℝ) * α).toNNReal M
  rw [Real.coe_toNNReal _ (by positivity), abs_sub_comm,
    show (N : ℝ) * α - M = N * (α - M / N) by field_simp, abs_mul, abs_of_pos hNpos,
    Real.sqrt_mul hNpos.le] at hcp
  have hinv : (N : ℝ)⁻¹ * √N = (√N)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [mul_assoc, Real.mul_self_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne'])
  rw [abs_mul, abs_of_pos (inv_pos.2 hNpos)]
  calc _ ≤ (N : ℝ)⁻¹ * (C * (√N * √α + N * |α - M / N|)) := by gcongr
    _ = C * ((N : ℝ)⁻¹ * √N * √α + (N : ℝ)⁻¹ * N * |α - M / N|) := by ring
    _ = C * (√α / √N + |α - (M : ℝ) / N|) := by
      rw [hinv, inv_mul_cancel₀ hNpos.ne', div_eq_inv_mul]; ring

/-- **The derivative in the mean number of patterns** (OpenAI, Lemma 5.3, Eq. (5.8)). With a
Poisson number of patterns with mean `t > 0`, the derivative of the mean free energy in `t` is the
mean increment from one more pattern. For patterns with any joint law and bounded `f`. -/
theorem hasDerivAt_integral_poissonMeasure_perceptronFreeEnergy (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) (hx : ∀ j, Measurable (x j)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ =>
        ∫ n, ∫ ξ, perceptronFreeEnergy f (fun a : Fin n => x a ξ) ∂P ∂poissonMeasure s.toNNReal)
      (∫ n, ∫ ξ, (perceptronFreeEnergy f (fun a : Fin (n + 1) => x a ξ) -
        perceptronFreeEnergy f (fun a : Fin n => x a ξ)) ∂P ∂poissonMeasure t.toNNReal) t := by
  simp only [perceptronFreeEnergy_eq_log_sum_exp_sum_range]
  exact hasDerivAt_integral_poissonMeasure_log_sum_exp_add_sum_range P
    (fun _ => aemeasurable_const) (fun j σ => (hf.comp ((continuous_const.dotProduct
      continuous_id).measurable.comp (hx j))).aemeasurable) (integrable_const _) (fun _ _ _ => hC _)
    ht

end PoissonNumberOfPatterns

/-- **The value of the variational formula depends on the function only through `V`:** if the
values `V(q)` of `f` and `g` differ by at most `ε` for all step paths, then the values `𝒫(α)` differ
by at most `α ε`. -/
theorem abs_perceptronParisiValue_sub_le (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
    (hg : Measurable g) (hgO : g =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α)
    (h : ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ 1 →
      |stepPathRecursion f 1 k ζ q - stepPathRecursion g 1 k ζ q| ≤ ε) :
    |perceptronParisiValue f α - perceptronParisiValue g α| ≤ α * ε := by
  obtain ⟨h1, h2⟩ := integrable_and_integrable_exp_of_isBigO hf hfO
  obtain ⟨h3, h4⟩ := integrable_and_integrable_exp_of_isBigO hg hgO
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (perceptronParisiValue_le_add_of_integrable hf h1 h2
      hg h3 h4 hα fun k ζ q hq hq1 => by linarith [(abs_le.1 (h k ζ q hq hq1)).2]),
    sub_le_iff_le_add'.2 (perceptronParisiValue_le_add_of_integrable hg h3 h4 hf h1 h2 hα
      fun k ζ q hq hq1 => by linarith [(abs_le.1 (h k ζ q hq hq1)).1])⟩

/-- **Smooth activation functions with compact support are enough** (the paper, Lemma 8.1). For
every measurable `f` of linear growth and every `ε > 0` there is one `C^∞` function `g` with compact
support such that, for all `N ≥ 1` and all `M`, the mean free energies of `f` and `g` with `M`
patterns differ by at most `ε M`, and such that the values `𝒫(α)` of the variational formula differ
by at most `α ε` for all `α ≥ 0`. -/
theorem exists_contDiff_forall_abs_perceptronFreeEnergy_sub_le (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ (N M : ℕ), N ≠ 0 → |∫ x, perceptronFreeEnergy g x ∂patternLaw[M, N] -
        ∫ x, perceptronFreeEnergy f x ∂patternLaw[M, N]| ≤ ε * M) ∧
      ∀ α, 0 ≤ α → |perceptronParisiValue g α - perceptronParisiValue f α| ≤ α * ε := by
  obtain ⟨g, C, hg, hgc, hgC, hlim⟩ := exists_seq_contDiff_tendsto_ae_of_isBigO hf hfO
  have hgO : ∀ n, g n =O[⊤] fun x => 1 + |x| := fun n => isBigO_top.2 ⟨C, fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |x|)] using hgC n x⟩
  have hB : ∀ t, Integrable (fun x => Real.exp (t * (C * (1 + |x|)))) (gaussianReal 0 1) :=
    fun t => by
      simpa only [zero_add, one_mul] using integrable_exp_mul_comp_gaussianReal_of_isBigO
        (U := fun x => C * (1 + |x|)) (by fun_prop) ((isBigO_refl _ _).const_mul_left C) t 0 1
  have hlim' := (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero).ae_le hlim
  have h1 := eventually_forall_abs_integral_log_sum_exp_sub_le (J := {p : ℕ × ℕ // p.1 ≠ 0})
    (S := fun p => Fin p.val.1 → ℤˣ) (ι := fun p => Fin p.val.2) (X := fun p => Fin p.val.1 → ℝ)
    (μ := fun p => Measure.pi fun _ : Fin p.val.1 => gaussianReal 0 1)
    (φ := fun p σ x => patternField[p.val.1, σ, x])
    (fun p σ => measurePreserving_patternField p.property σ) (fun p _ => -Real.log (2 ^ p.val.1)) hf
    (fun n => (hg n).continuous.measurable) (fun n => ae_of_all _ (hgC n)) hB hlim' hε
  have h2 := eventually_forall_abs_stepPathRecursion_sub_lt hf hfO
    (fun n => (hg n).continuous.measurable) hgC zero_le_one (by rwa [Real.toNNReal_one]) hε
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  refine ⟨g n, hg n, hgc n, fun N M hN => ?_, fun α hα => ?_⟩
  · simpa only [← perceptronFreeEnergy_eq_log_sum_exp, Fintype.card_fin] using hn1 ⟨(N, M), hN⟩
  · exact abs_perceptronParisiValue_sub_le (hg n).continuous.measurable (hgO n) hf hfO hα
      fun k ζ q hq hq1 => (hn2 k ζ q hq hq1).le

/-- The energy of a configuration in the perturbed perceptron is a measurable function of the
patterns and of the perturbation. -/
theorem measurable_perturbedPerceptron_energy (hf : Measurable f) (M : ℕ) (s : ℝ) (y : ℕ → ℝ)
    (σ : Fin N → ℤˣ) : Measurable fun z : (Fin M → Fin N → ℝ) ×
      (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) =>
        ∑ a, f patternField[N, σ, z.1 a] + perturbation[N, s, y, σ, z.2] :=
  (Finset.measurable_fun_sum _ fun a _ => hf.comp (by fun_prop)).add
    ((measurable_tsum_dotProduct _).comp measurable_snd)

/-- The law of the overlap array obtained by sampling from the perturbed perceptron Gibbs
measure and averaging over the disorder. -/
scoped notation "perturbedPerceptronOverlapLaw[" N ", " M ", " f ", " s ", " y "]" =>
  (Measure.map (fun σ k k' => overlap[N, σ k, σ k'])
    (Measure.bind (Measure.prod patternLaw[M, N] tensorField[N]) fun z =>
      Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ a, f patternField[N, σ, (Prod.fst z) a] + perturbation[N, s, y, σ, Prod.snd z]))

/-- Shared Gram-array and exchangeability upgrade from `GhirlandaGuerra` to
`IsGhirlandaGuerraOverlapLaw 1` for the perturbed perceptron. -/
private theorem isGhirlandaGuerraOverlapLaw_of_ghirlandaGuerra_perceptron {ι : Type*}
    {l' : Filter ι} [l'.NeBot] {N M : ι → ℕ} (hN : ∀ i, N i ≠ 0) (hf : Measurable f)
    {s : ι → ℝ} {y : ι → ℕ → ℝ} {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hlim : Tendsto Λ l' (𝓝 Λ'))
    (hΛ : ∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i])
    (hGG : GhirlandaGuerra (Λ' : Measure (ℕ → ℕ → ℝ))) :
    IsGhirlandaGuerraOverlapLaw 1 (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  have hK : ∀ i (σ : Fin (N i) → ℤˣ), overlap[N i, σ, σ] = 1 := fun i σ =>
    inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 (hN i)) σ
  have hgram := fun i => annealed_gram_array (P := patternLaw[M i, N i].prod tensorField[N i])
    (measurable_count_tilted _ (measurable_perturbedPerceptron_energy hf (M i) (s i) (y i)))
    (c := fun σ τ => overlap[N i, σ, τ])
    (measurable_of_finite _)
    (Matrix.posSemidef_of_const_mul_dotProduct _ (by positivity)) (measurableSet_singleton 1)
    (hK i) (hΛ i)
  have hD := Matrix.isCompact_setOf_posSemidef_diag_mem (𝕜 := ℝ) (B := fun _ : ℕ => {1})
    fun _ => isCompact_singleton
  have hmem := (isCompact_setOf_exchangeable_arrays hD).isClosed.mem_of_tendsto hlim
    (.of_forall fun i => ⟨(hgram i).2.1, fun e he =>
      ProbabilityMeasure.toMeasure_injective ((hgram i).2.2 e he)⟩)
  exact ⟨hGG, fun e _ => congrArg ProbabilityMeasure.toMeasure
      (hmem.2 e e.injective),
    hmem.1.mono fun _ h => h.1, hmem.1.mono fun _ h => h.2⟩

/-- **Overlap identities on uniform good parameter sets for the perturbed perceptron** (OpenAI
Lemma 6.1). For perceptrons with `N i` spins, `M i` patterns, and perturbation scale `s i` with
`s i → ∞` and `M i / (s i)⁴ → 0` (for example `s N = N^{3/8}` and `M N = ⌊α N⌋ - 2`), there exist
measurable sets `S i ⊆ [1, 2]^ℕ` whose product uniform probability tends to `1` such that for
*every* sequence `y i` eventually lying in `S i`, every weak limit of the overlap arrays is a
Ghirlanda–Guerra overlap law. Holds for every measurable `f` with `𝔼 exp |f(G)| < ∞`. -/
theorem exists_good_parameters_forall_ghirlandaGuerra_perceptron {ι : Type*}
    {l : Filter ι} {N M : ι → ℕ} (hN : ∀ᶠ i in l, N i ≠ 0) (hf : Measurable f)
    (hfe : Integrable (fun y => Real.exp |f y|) (gaussianReal 0 1)) {s : ι → ℝ}
    (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, ∀ y ∈ S i, ∀ p, y p ∈ Set.Icc 1 2) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (y : ι → ℕ → ℝ), (∀ᶠ i in l, y i ∈ S i) →
        ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
          (∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i]) →
          IsGhirlandaGuerraOverlapLaw 1 (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  -- the indices with `N i ≠ 0` and `0 < s i`; they are eventually all indices
  let J := {i // N i ≠ 0 ∧ 0 < s i}
  have hev : {i | N i ≠ 0 ∧ 0 < s i} ∈ l := hN.and (hst.eventually_gt_atTop 0)
  have hc : Tendsto ((↑) : J → ι) (comap (↑) l) l := tendsto_comap
  have hK : ∀ (i : J) (σ : Fin (N i) → ℤˣ), overlap[N i, σ, σ] = 1 := fun i σ =>
    inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 i.property.1) σ
  obtain ⟨S, hS, hbox, hS1, hGG⟩ :=
    exists_good_parameters_forall_ghirlandaGuerra_of_independent_terms (ι := J)
      (α := fun i => Fin (N i) → ℤˣ) (κ := fun i => Fin (M i)) (X := fun i _ => Fin (N i) → ℝ)
      (μ := fun i _ => Measure.pi fun _ => gaussianReal 0 1)
      (g := fun i _ σ x => f patternField[N i, σ, x]) (fun i _ σ => hf.comp (by fun_prop))
      (fun i _ => integrable_comp_patternField i.property.1 hfe)
      (C := fun _ _ => ∫ y, Real.exp |f y| ∂gaussianReal 0 1)
      (fun i _ σ => (integral_comp_patternField i.property.1 hfe.aestronglyMeasurable σ).le)
      (fun _ _ => 0) (fun i => i.property.2) (hst.comp hc) (by
        simpa [mul_div_right_comm] using
          (hMs.comp hc).mul_const (∫ y, Real.exp |f y| ∂gaussianReal 0 1))
      (fun i => tensor_dotProduct_tensor) hK
      (G := fun i y z => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
        ∑ a, f patternField[N i, σ, z.1 a] + perturbation[N i, s i, y, σ, z.2])
      (fun i y z => by simp only [zero_add])
  refine ⟨fun i => if h : N i ≠ 0 ∧ 0 < s i then S ⟨i, h⟩ else Set.univ.pi fun _ => Set.Icc 1 2,
    fun i => ?_, fun i y hy p => ?_, ?_, fun y hy {l' _ Λ Λ'} hl hlim hΛ => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hS _
    · exact .univ_pi fun _ => measurableSet_Icc
  · dsimp only at hy
    split_ifs at hy with h
    · exact hbox _ y hy p
    · exact hy p (Set.mem_univ p)
  · refine tendsto_def.2 fun A hA => ?_
    obtain ⟨B, hB, hBA⟩ := mem_comap.1 (hS1 hA)
    filter_upwards [hB, hev] with i hi h
    have := hBA (show (⟨i, h⟩ : J) ∈ _ from hi)
    simpa only [Set.mem_preimage, dite_eq_left h] using this
  · have : (comap ((↑) : J → ι) l').NeBot :=
      comap_coe_neBot_of_le_principal (le_principal_iff.2 (hl hev))
    have hc' : Tendsto ((↑) : J → ι) (comap (↑) l') l' := tendsto_comap
    refine isGhirlandaGuerraOverlapLaw_of_ghirlandaGuerra_perceptron (fun i : J => i.property.1) hf
      (hlim.comp hc') (fun i => hΛ i) (hGG (fun i => y i) ?_ (comap_mono hl) (hlim.comp hc')
        fun i => hΛ i)
    filter_upwards [hc.eventually hy] with i hi
    exact (by simpa only [dite_eq_left i.property] using hi : y i ∈ S i)

/-- **The perturbed perceptron satisfies the Ghirlanda–Guerra identities in the limit** (the paper,
Section 4, after Panchenko, Section 3.2). Consider perceptrons with `N i` spins and `M i` patterns,
and add to the energy the perturbation with the weight `s i`, where `s i → ∞` and
`M i / (s i)⁴ → 0`. Then there are parameters in `[1, 2]` such that every weak limit of the laws of
the array of the overlaps of infinitely many replicas is the law of a Gram array with the diagonal
`1` that is invariant under permutations and satisfies the Ghirlanda–Guerra identities. The
activation function is only measurable, with `𝔼 exp |f(G)| < ∞`. The parameters are chosen in the
sets of `exists_good_parameters_forall_ghirlandaGuerra_perceptron`. -/
theorem exists_parameters_forall_isGhirlandaGuerraOverlapLaw_perceptron {ι : Type*}
    {l : Filter ι} {N M : ι → ℕ} (hN : ∀ᶠ i in l, N i ≠ 0) (hf : Measurable f)
    (hfe : Integrable (fun y => Real.exp |f y|) (gaussianReal 0 1)) {s : ι → ℝ}
    (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0)) :
    ∃ y : ι → ℕ → ℝ, (∀ i p, y i p ∈ Set.Icc 1 2) ∧
      ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
        {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
        (∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i]) →
        IsGhirlandaGuerraOverlapLaw 1 (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  obtain ⟨S, hSm, -, hSlim, hGG⟩ :=
    exists_good_parameters_forall_ghirlandaGuerra_perceptron hN hf hfe hst hMs
  obtain ⟨y, δ, -, hy, hyS⟩ := exists_eventually_mem_of_tendsto_measureReal_one
    (A := fun _ _ => (0 : ℝ)) (fun _ => integrable_const _) (m := 0)
    (fun _ => ae_of_all _ fun _ => le_rfl) (M := 0) (fun _ => by simp) hSm hSlim
    (p := fun _ y => ∀ p, y p ∈ Set.Icc 1 2) fun _ =>
      Measure.ae_forall_infinitePi fun _ => ae_restrict_mem measurableSet_Icc
  exact ⟨y, fun i => (hy i).1, fun hl hlim hΛ => hGG y hyS hl hlim hΛ⟩

/-- A single sequence of good parameter sets works for a finite family of pattern
counts. For Proposition 6.2 the family consists of the full and omitted counts. -/
theorem exists_good_parameters_forall_ghirlandaGuerra_perceptron_finset {ι J : Type*}
    {l : Filter ι} {N : ι → ℕ} {M : J → ι → ℕ} (A : Finset J)
    (hN : ∀ᶠ i in l, N i ≠ 0) (hf : Measurable f)
    (hfe : Integrable (fun y => Real.exp |f y|) (gaussianReal 0 1)) {s : ι → ℝ}
    (hst : Tendsto s l atTop)
    (hM : ∀ j ∈ A, Tendsto (fun i => M j i / s i ^ 4) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, ∀ y ∈ S i, ∀ p, y p ∈ Set.Icc 1 2) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (y : ι → ℕ → ℝ), (∀ᶠ i in l, y i ∈ S i) →
        ∀ j ∈ A, ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Γ) →
          (∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M j i, f, s i, y i]) →
          IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) := by
  choose S hS hbox hlim hGG using fun j hj =>
    exists_good_parameters_forall_ghirlandaGuerra_perceptron hN hf hfe hst (hM j hj)
  have hμ : Tendsto (fun _ : ι => uniformParameters[ℕ].real Set.univ) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)))
  have hB : MeasurableSet {y : ℕ → ℝ | ∀ p, y p ∈ Set.Icc 1 2} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun p => measurable_pi_apply p measurableSet_Icc
  have hB1 : uniformParameters[ℕ].real {y : ℕ → ℝ | ∀ p, y p ∈ Set.Icc 1 2} = 1 := by
    have h : ∀ᵐ y ∂uniformParameters[ℕ], ∀ p, y p ∈ Set.Icc (1 : ℝ) 2 :=
      Measure.ae_forall_infinitePi fun _ => ae_restrict_mem measurableSet_Icc
    rw [measureReal_congr (eventuallyEqSet_univ.2 h), probReal_univ]
  refine ⟨fun i => (⋂ j ∈ A.attach, S j j.property i) ∩ {y | ∀ p, y p ∈ Set.Icc 1 2},
    fun i => (A.attach.measurableSet_biInter fun j _ => hS j j.property i).inter hB,
    fun i y hy => hy.2, tendsto_measureReal_inter_of_tendsto_univ hμ (fun _ => hB)
      (tendsto_measureReal_biInter_finset_of_tendsto_univ A.attach
        (S := fun j : A => S j j.property) hμ (fun j _ => hS j j.property)
        fun j _ => hlim j j.property) (tendsto_const_nhds.congr fun _ => hB1.symm), ?_⟩
  intro y hy j hj l' _ Λ Γ hl hΛ heq
  exact hGG j hj y (hy.mono fun _ h => Set.mem_iInter₂.1 h.1 ⟨j, hj⟩ (A.mem_attach _)) hl hΛ heq

end SpinGlasses
