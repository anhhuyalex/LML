/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternIncrement
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableLogIntegralExp

/-!
# The Ising perceptron with a random activation function for each pattern

In this model each pattern consists of a type `θ` with the law `ν` and an independent standard
Gaussian vector `y ∈ ℝ^N`. The pattern `(θ, y)` contributes the energy `f θ (N^{-1/2} σ · y)` to the
configuration `σ`. So the free energy is `SpinGlasses.isingPatternFreeEnergy` for the pattern space
`Θ × ℝ^N`. The perceptron with one activation function is the case of a constant family `f`.

## Main results

* `SpinGlasses.integral_comp_isingPatternFreeEnergy_const_eq`: the case of one activation function.
* `SpinGlasses.tendsto_integral_log_integral_exp_typedField_comp`: the mean free energy of a fresh
  pattern converges to the mean over the types of the values of the recursion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Function
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The law of a pattern that consists of a type with the law `ν` and an independent standard
Gaussian vector in `ℝ^N`. -/
scoped notation "typedPatternLaw[" ν ", " N "]" =>
  Measure.prod ν (Measure.pi fun _ : Fin N => gaussianReal 0 1)

/-- The energy `f θ (N^{-1/2} σ · y)` of a pattern `(θ, y)` at the configuration `σ`. -/
scoped notation "typedEnergy[" N ", " f "]" =>
  (fun (σ : Fin N → ℤˣ) y => f (Prod.fst y) patternField[N, σ, Prod.snd y])

/-- The free energy of `M` patterns whose energies are at most `C` in absolute value is at most
`C M` in absolute value. -/
theorem abs_isingPatternFreeEnergy_le {𝒳 : Type*} {N M : ℕ} {U : (Fin N → ℤˣ) → 𝒳 → ℝ} {C : ℝ}
    (hC : ∀ σ y, |U σ y| ≤ C) (x : Fin M → 𝒳) : |isingPatternFreeEnergy U x| ≤ C * M := by
  have h := abs_log_inv_card_mul_sum_exp_le (fun σ : Fin N → ℤˣ => ∑ a, U σ (x a)) (M := C * M)
    fun σ => (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun a _ => hC σ (x a)).trans_eq (by simp [mul_comm]))
  simpa [isingPatternFreeEnergy_def, Fintype.card_units_int] using h

/-- The mean free energy of `M` patterns with any joint law, whose energies are at most `C` in
absolute value, is at most `C M` in absolute value. -/
theorem abs_integral_isingPatternFreeEnergy_le {𝒳 Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {N M : ℕ} {U : (Fin N → ℤˣ) → 𝒳 → ℝ} {C : ℝ}
    (hC : ∀ σ y, |U σ y| ≤ C) (x : Ξ → Fin M → 𝒳) :
    |∫ ξ, isingPatternFreeEnergy U (x ξ) ∂P| ≤ C * M := by
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_of_ae_norm_le (f := fun ξ => isingPatternFreeEnergy U (x ξ))
      (ae_of_all P fun ξ => abs_isingPatternFreeEnergy_le hC (x ξ))

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {f : Θ → ℝ → ℝ}

theorem measurable_typedEnergy (hf : Measurable (uncurry f)) {N : ℕ} (σ : Fin N → ℤˣ) :
    Measurable (typedEnergy[N, f] σ) :=
  hf.comp (by fun_prop : Measurable fun y : Θ × (Fin N → ℝ) => (y.1, patternField[N, σ, y.2]))

/-- If the types are forgotten, then the patterns are independent with the same laws. -/
theorem measurePreserving_snd_pi_prod [IsProbabilityMeasure ν] {X : Type*} [MeasurableSpace X]
    {M : ℕ} (ρ : Fin M → Measure X) [∀ a, SigmaFinite (ρ a)] :
    MeasurePreserving (fun (x : Fin M → Θ × X) a => (x a).2)
      (Measure.pi fun a => ν.prod (ρ a)) (Measure.pi ρ) :=
  measurePreserving_pi _ ρ fun _ => measurePreserving_snd (μ := ν)

/-- **One activation function is the case of a constant family:** the types have no effect on the
free energy, so the mean of every function `F` of it is the same, for any laws `ρ a` of
the patterns. -/
theorem integral_comp_isingPatternFreeEnergy_const_eq [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : Measurable f) {N M : ℕ} (ρ : Fin M → Measure (Fin N → ℝ)) [∀ a, SigmaFinite (ρ a)]
    {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ x, F (isingPatternFreeEnergy typedEnergy[N, fun _ : Θ => f] x)
        ∂(Measure.pi fun a => ν.prod (ρ a)) =
      ∫ x, F (perceptronFreeEnergy f x) ∂(Measure.pi ρ) :=
  (measurePreserving_snd_pi_prod ρ).integral_comp_of_aestronglyMeasurable
    (g := fun x => F (perceptronFreeEnergy f x))
    (hF.comp (measurable_perceptronFreeEnergy hf)).aestronglyMeasurable

/-- The mean free energy for a constant family is the one of the perceptron. -/
theorem integral_isingPatternFreeEnergy_const_eq [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : Measurable f) {N M : ℕ} (ρ : Fin M → Measure (Fin N → ℝ)) [∀ a, SigmaFinite (ρ a)] :
    ∫ x, isingPatternFreeEnergy typedEnergy[N, fun _ : Θ => f] x
        ∂(Measure.pi fun a => ν.prod (ρ a)) =
      ∫ x, perceptronFreeEnergy f x ∂(Measure.pi ρ) :=
  integral_comp_isingPatternFreeEnergy_const_eq hf ρ measurable_id

/-- **The mean free energy of a fresh pattern with a random type.** In the situation of
`tendsto_integral_log_integral_exp_patternField_comp`, with a uniformly bounded family `F` of
functions in place of one function, the mean of `log ⟨exp F_θ(N^{-1/2} spin(s) · x)⟩` for an
independent pattern `(θ, x)` converges to the mean over `θ` of the values of the recursion. -/
theorem tendsto_integral_log_integral_exp_typedField_comp [IsProbabilityMeasure ν] {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {N : ι → ℕ} (hN : ∀ i, N i ≠ 0)
    {F : Θ → ℝ → ℝ} (hF : Measurable (uncurry F)) {C : ℝ} (hC : ∀ θ x, |F θ x| ≤ C)
    {S : ι → Type} {A : ι → Type*} [∀ i, Finite (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSingletonClass (S i)] [∀ i, MeasurableSpace (A i)] {μ : ∀ i, Measure (A i)}
    [∀ i, IsProbabilityMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
    [∀ i a, IsProbabilityMeasure (G i a)] (hG : ∀ i, Measurable (G i))
    (spin : ∀ i, S i → Fin (N i) → ℤˣ) {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} {p : ℝ → ℝ}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ x, Real.log (∫ s, Real.exp (typedEnergy[N i, F] (spin i s) x)
        ∂G i a) ∂typedPatternLaw[ν, N i] ∂μ i) l
      (𝓝 (∫ θ, monotonePathRecursion (F θ) 1 p ∂ν)) := by
  exact tendsto_integral_log_integral_exp_prod hG
    (fun i => measurable_from_prod_countable_right fun s => measurable_typedEnergy hF (spin i s))
    (fun _ _ _ => hC _ _) (ae_of_all _ fun θ =>
      tendsto_integral_log_integral_exp_patternField_comp hN hF.of_uncurry_left
        (isBigO_one_add_abs_of_forall_abs_le (hC θ)) hG spin hΛ hlim hΓ hp)

/-- The limit of `tendsto_integral_log_integral_exp_typedField_comp` along any filter, for finitely
many types. -/
theorem tendsto_integral_log_integral_exp_typedField_comp_of_finite [Finite Θ]
    [MeasurableSingletonClass Θ] [IsProbabilityMeasure ν] {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : ∀ i, N i ≠ 0) {F : Θ → ℝ → ℝ} (hF : ∀ θ, Measurable (F θ)) {C : ℝ}
    (hC : ∀ θ x, |F θ x| ≤ C) {S : ι → Type} {A : ι → Type*} [∀ i, Finite (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
    [∀ i, MeasurableSpace (A i)] {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ∀ i, A i → Measure (S i)} [∀ i a, IsProbabilityMeasure (G i a)]
    (hG : ∀ i, Measurable (G i)) (spin : ∀ i, S i → Fin (N i) → ℤˣ)
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} {p : ℝ → ℝ}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ x, Real.log (∫ s, Real.exp (typedEnergy[N i, F] (spin i s) x)
        ∂G i a) ∂typedPatternLaw[ν, N i] ∂μ i) l
      (𝓝 (∫ θ, monotonePathRecursion (F θ) 1 p ∂ν)) := by
  have := Fintype.ofFinite Θ
  have hF' : Measurable (uncurry F) := measurable_from_prod_countable_right hF
  simp only [fun i => (integral_log_integral_exp_prod_eq (hG i)
    (u := fun s => typedEnergy[N i, F] (spin i s))
    (measurable_from_prod_countable_right fun s => measurable_typedEnergy hF' (spin i s))
    (fun _ _ => hC _ _) (μ i) ν (Measure.pi fun _ : Fin (N i) => gaussianReal 0 1)).1]
  simp only [integral_fintype .of_finite]
  exact tendsto_finsetSum _ fun θ _ => (tendsto_integral_log_integral_exp_patternField_comp hN
    (hF θ) (isBigO_one_add_abs_of_forall_abs_le (hC θ)) hG spin hΛ hlim hΓ hp).const_smul _

end SpinGlasses
