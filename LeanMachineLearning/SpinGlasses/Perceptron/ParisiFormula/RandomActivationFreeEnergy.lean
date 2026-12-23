/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternIncrement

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
  simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (f := fun ξ => isingPatternFreeEnergy U (x ξ))
      (ae_of_all P fun ξ => abs_isingPatternFreeEnergy_le hC (x ξ))

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {f : Θ → ℝ → ℝ}

theorem measurable_typedEnergy (hf : Measurable (uncurry f)) {N : ℕ} (σ : Fin N → ℤˣ) :
    Measurable (typedEnergy[N, f] σ) :=
  hf.comp (by fun_prop : Measurable fun y : Θ × (Fin N → ℝ) => (y.1, patternField[N, σ, y.2]))

/-- If the types are forgotten, then the patterns are independent standard Gaussian vectors. -/
theorem measurePreserving_snd_typedPatternLaw [IsProbabilityMeasure ν] (N M : ℕ) :
    MeasurePreserving (fun (x : Fin M → Θ × (Fin N → ℝ)) a => (x a).2)
      (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) patternLaw[M, N] :=
  measurePreserving_pi _ (fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    fun _ => measurePreserving_snd (μ := ν)

/-- **One activation function is the case of a constant family:** the types have no effect on the
free energy, so the mean of every function `F` of it is the same. -/
theorem integral_comp_isingPatternFreeEnergy_const_eq [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : Measurable f) (N M : ℕ) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ x, F (isingPatternFreeEnergy typedEnergy[N, fun _ : Θ => f] x)
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) =
      ∫ x, F (perceptronFreeEnergy f x) ∂patternLaw[M, N] :=
  (measurePreserving_snd_typedPatternLaw N M).integral_comp_of_aestronglyMeasurable
    (g := fun x => F (perceptronFreeEnergy f x))
    (hF.comp (measurable_perceptronFreeEnergy hf)).aestronglyMeasurable

/-- The mean free energy for a constant family is the one of the perceptron. -/
theorem integral_isingPatternFreeEnergy_const_eq [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : Measurable f) (N M : ℕ) :
    ∫ x, isingPatternFreeEnergy typedEnergy[N, fun _ : Θ => f] x
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) =
      ∫ x, perceptronFreeEnergy f x ∂patternLaw[M, N] :=
  integral_comp_isingPatternFreeEnergy_const_eq hf N M measurable_id

/-- **Conditioning on the type of a fresh pattern.** For a random probability measure `G a` on a
finite set and a uniformly bounded family `F`, the mean of `log ⟨exp F_θ(N^{-1/2} spin(s) · x)⟩` for
an independent pattern `(θ, x)` is the mean over `θ` of the means for the types `θ`, and these are
bounded and depend measurably on `θ`. -/
theorem integral_log_integral_exp_typedEnergy_eq [IsProbabilityMeasure ν] {N : ℕ}
    {F : Θ → ℝ → ℝ} (hF : Measurable (uncurry F)) {C : ℝ} (hC : ∀ θ x, |F θ x| ≤ C)
    {S A : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {G : A → Measure S} [∀ a, IsProbabilityMeasure (G a)]
    (hG : Measurable G) (spin : S → Fin N → ℤˣ) :
    ∫ a, ∫ x, Real.log (∫ s, Real.exp (typedEnergy[N, F] (spin s) x) ∂G a)
        ∂typedPatternLaw[ν, N] ∂μ =
      ∫ θ, ∫ a, ∫ x, Real.log (∫ s, Real.exp (F θ patternField[N, spin s, x]) ∂G a)
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ∂μ ∂ν ∧
    AEStronglyMeasurable (fun θ => ∫ a, ∫ x, Real.log (∫ s,
      Real.exp (F θ patternField[N, spin s, x]) ∂G a)
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ∂μ) ν ∧
    ∀ θ, |∫ a, ∫ x, Real.log (∫ s, Real.exp (F θ patternField[N, spin s, x]) ∂G a)
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ∂μ| ≤ C := by
  have hm := measurable_log_integral_exp_of_measurable_measure hG
    (u := fun (s : S) (x : Θ × (Fin N → ℝ)) => typedEnergy[N, F] (spin s) x)
    (measurable_from_prod_countable_right fun s => measurable_typedEnergy hF (spin s))
  have hb (a : A) (x : Θ × (Fin N → ℝ)) :
      |Real.log (∫ s, Real.exp (typedEnergy[N, F] (spin s) x) ∂G a)| ≤ C :=
    abs_log_integral_exp_le_of_ae_abs_le (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun _ => hC _ _)
  let J (q : Θ × A) : ℝ := ∫ x, Real.log (∫ s, Real.exp (F q.1 patternField[N, spin s, x]) ∂G q.2)
    ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
  have hJ : StronglyMeasurable J :=
    StronglyMeasurable.integral_prod_right' (f := fun q : (Θ × A) × (Fin N → ℝ) =>
      Real.log (∫ s, Real.exp (F q.1.1 patternField[N, spin s, q.2]) ∂G q.1.2))
      (hm.comp (by fun_prop : Measurable fun q : (Θ × A) × (Fin N → ℝ) =>
        (q.1.2, (q.1.1, q.2)))).stronglyMeasurable
  have hJb (q : Θ × A) : ‖J q‖ ≤ C :=
    (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun x =>
      hb q.2 (q.1, x))).trans_eq (by simp)
  refine ⟨?_, hJ.integral_prod_right'.aestronglyMeasurable, fun θ => by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun a => hJb (θ, a))⟩
  rw [integral_integral_swap (f := fun θ a => J (θ, a))
    (.of_bound hJ.aestronglyMeasurable C (ae_of_all _ hJb))]
  exact integral_congr_ae (ae_of_all _ fun a => integral_prod _
    (.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable C (ae_of_all _ (hb a))))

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
  have h (i : ι) := integral_log_integral_exp_typedEnergy_eq (ν := ν) (μ := μ i) hF hC (hG i)
    (spin i)
  simp only [(h _).1]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun i => (h i).2.1) (.of_forall fun i => ae_of_all _ (h i).2.2)
    (integrable_const C)
    (ae_of_all _ fun θ => tendsto_integral_log_integral_exp_patternField_comp hN
      hF.of_uncurry_left (isBigO_one_add_abs_of_forall_abs_le (hC θ)) hG spin hΛ hlim hΓ hp)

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
  simp only [fun i => (integral_log_integral_exp_typedEnergy_eq (ν := ν) (μ := μ i)
    (measurable_from_prod_countable_right hF) hC (hG i) (spin i)).1]
  simp only [integral_fintype .of_finite]
  exact tendsto_finsetSum _ fun θ _ => (tendsto_integral_log_integral_exp_patternField_comp hN
    (hF θ) (isBigO_one_add_abs_of_forall_abs_le (hC θ)) hG spin hΛ hlim hΓ hp).const_smul _

end SpinGlasses
