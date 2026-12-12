/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinSolution
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.MarkLawCanonical

/-!
# The continuous-spin quantities only depend on the law of the function-valued mark

The Section 6.6 objects `siteDensityLaw` and `continuousSpinOperator` depend on the marks `t` of the
clauses only through the functions `θ t`. For a measurable relabelling `f : T → T'` with
`θ t = θ' (f t)` they are therefore the corresponding objects of `(T', ν.map f, θ')`, and so is the
supremum `continuousSpinCost`. This is the continuous-spin counterpart of
`SpinGlasses.coupledAt_eq_of_comp`.

## Main declarations

* `SpinGlasses.gibbsSiteDensity_comp_marks`, `SpinGlasses.siteDensityLaw_comp_marks`.
* `SpinGlasses.continuousSpinOperator_comp_marks`.
* `SpinGlasses.continuousSpinCost_comp_marks`.
* `SpinGlasses.ContinuousBoundedMarks`, the canonical model of the marks: the continuous bounded
  functions of the spins of a clause, on which the evaluation at a variable spin is jointly
  measurable (`measurable_uncurry_val_continuousBoundedMarks`) and the sup norm is measurable.
* `SpinGlasses.exists_continuousSpinCost_le_of_law` (Theorem 6.6.4) and
  `SpinGlasses.exists_coupling_siteDensities_le_of_law` (Theorem 6.6.8): the engine theorems of
  `ContinuousSpinSolution` with the symmetry hypothesis `hperm` in coupling form replaced by the
  function law form `ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ`. The bound `Sθ` is replaced by the
  sup norm of the mark on the canonical model (`canonical_bound_hypotheses`: the numerical
  hypotheses and the recursion are monotone in the bound).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace SpinGlasses

variable {ι α T T' : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace α] {q : ℕ}

/-- The Gibbs density of a site only depends on the marks through the functions `θ t`. -/
theorem gibbsSiteDensity_comp_marks {p : ℕ} {θ : T → (Fin p → α) → ℝ}
    {θ' : T' → (Fin p → α) → ℝ} {f : T → T'} (hθ : ∀ t, θ t = θ' (f t)) (η : Measure α)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T) (i : ι) :
    gibbsSiteDensity p θ η r t i = gibbsSiteDensity p θ' η r (fun I k => f (t I k)) i := by
  simp only [gibbsSiteDensity, dilutedEnergy, hθ]

variable (η : Measure α) [MeasurableSpace (Lp ℝ 1 η)] [MeasurableSpace T] [MeasurableSpace T']

/-- **The law of the Gibbs densities only depends on the law of the function-valued mark.** -/
theorem siteDensityLaw_comp_marks [IsProbabilityMeasure η] [BorelSpace (Lp ℝ 1 η)]
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
    {θ : T → (Fin (q + 1) → α) → ℝ} {θ' : T' → (Fin (q + 1) → α) → ℝ} {f : T → T'}
    (hf : Measurable f) (hθ : ∀ t, θ t = θ' (f t)) (hθ'm : Measurable (uncurry θ'))
    {Sθ' : T' → ℝ} (hS : ∀ t x, |θ' t x| ≤ Sθ' t) (ν : Measure T) [IsProbabilityMeasure ν]
    (lam : ℝ≥0) (ι : Type*) [Fintype ι] [LinearOrder ι] :
    siteDensityLaw η θ ν lam ι = siteDensityLaw η θ' (ν.map f) lam ι := by
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  rw [siteDensityLaw, siteDensityLaw, ← map_dilutedDisorder_comp_marks hf ν lam,
    Measure.map_map (measurable_gibbsSiteDensity η hθ'm (fun t x => le_of_abs_le (hS t x)))
      (measurable_prodMap_comp_disorder hf)]
  exact congrArg (fun F => Measure.map F (dilutedDisorder ι (q + 1) ν lam))
    (funext fun ω => funext fun i => gibbsSiteDensity_comp_marks hθ η _ _ i)

/-- **The operator `T_γ` only depends on the law of the function-valued mark.** -/
theorem continuousSpinOperator_comp_marks [IsProbabilityMeasure η] [BorelSpace (Lp ℝ 1 η)]
    [SecondCountableTopology (Lp ℝ 1 η)] {θ : T → (Fin (q + 1) → α) → ℝ}
    {θ' : T' → (Fin (q + 1) → α) → ℝ} {f : T → T'} (hf : Measurable f)
    (hθ : ∀ t, θ t = θ' (f t)) (hθ'm : Measurable (uncurry θ')) {Sθ' : T' → ℝ}
    (hS : ∀ t x, |θ' t x| ≤ Sθ' t) (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {g | 0 ≤ᵐ[η] g ∧ ∫ x, g x ∂η = 1} = 1) :
    continuousSpinOperator η θ ν γ μ = continuousSpinOperator η θ' (ν.map f) γ μ := by
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hG : Measurable (Prod.map id (Prod.map (f ∘ ·) id) :
      ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) → ℕ × ((ℕ → T') × (ℕ × ℕ → Lp ℝ 1 η))) :=
    measurable_id.prodMap ((measurable_pi_iff.2 fun k => hf.comp (measurable_pi_apply k)).prodMap
      measurable_id)
  have hmap : ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => μ))).map (Prod.map id (Prod.map (f ∘ ·) id)) =
      (poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν.map f).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => μ)) := by
    have hg : Measurable fun (x : ℕ → T) (k : ℕ) => f (x k) :=
      measurable_pi_iff.2 fun k => hf.comp (measurable_pi_apply k)
    have h1 := Measure.map_prod_map (Measure.infinitePi fun _ : ℕ => ν)
      (Measure.infinitePi fun _ : ℕ × ℕ => μ) hg measurable_id
    rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν) (f := fun _ => f) fun _ => hf,
      Measure.map_id] at h1
    have h2 := Measure.map_prod_map (poissonMeasure γ) ((Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => μ)) measurable_id (hg.prodMap measurable_id)
    rw [Measure.map_id, ← h1] at h2
    exact h2.symm
  have hae := aemeasurable_continuousSpinField (η := η) (q := q) hθ'm hS (ν.map f) γ μ hμ
  rw [continuousSpinOperator, continuousSpinOperator, ← hmap,
    AEMeasurable.map_map_of_aemeasurable (hmap ▸ hae) hG.aemeasurable]
  exact congrArg (fun F => Measure.map F _) (funext fun p => by
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, hθ])

/-- **The cost `continuousSpinCost` only depends on the law of the function-valued mark**: it is
the same for `(T, ν, θ)` and for `(T', ν.map f, θ')` when `θ = θ' ∘ f`. -/
theorem continuousSpinCost_comp_marks [IsProbabilityMeasure η] [BorelSpace (Lp ℝ 1 η)]
    [SecondCountableTopology (Lp ℝ 1 η)] [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
    {θ : T → (Fin (q + 1) → α) → ℝ} {θ' : T' → (Fin (q + 1) → α) → ℝ} {f : T → T'}
    (hf : Measurable f) (hθ : ∀ t, θ t = θ' (f t)) (hθ'm : Measurable (uncurry θ'))
    {Sθ' : T' → ℝ} (hS : ∀ t x, |θ' t x| ≤ Sθ' t) (ν : Measure T) [IsProbabilityMeasure ν]
    (γ : ℝ≥0) (N k : ℕ) :
    continuousSpinCost η θ ν γ N k = continuousSpinCost η θ' (ν.map f) γ N k := by
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  rw [continuousSpinCost, continuousSpinCost]
  refine congrArg sSup (Set.ext fun x => ?_)
  constructor
  · rintro ⟨ι, i1, i2, hN, lam, hl, A, hA, μ, hμp, hμ, hfix, rfl⟩
    refine ⟨ι, i1, i2, hN, lam, hl, A, hA, μ, hμp, hμ, ?_, ?_⟩
    · rwa [← continuousSpinOperator_comp_marks η hf hθ hθ'm hS ν γ μ hμ]
    · rw [← siteDensityLaw_comp_marks η hf hθ hθ'm hS ν lam ι]
  · rintro ⟨ι, i1, i2, hN, lam, hl, A, hA, μ, hμp, hμ, hfix, rfl⟩
    refine ⟨ι, i1, i2, hN, lam, hl, A, hA, μ, hμp, hμ, ?_, ?_⟩
    · rwa [continuousSpinOperator_comp_marks η hf hθ hθ'm hS ν γ μ hμ]
    · rw [siteDensityLaw_comp_marks η hf hθ hθ'm hS ν lam ι]

end SpinGlasses

namespace SpinGlasses

section CanonicalMarks

variable {X : Type*} [TopologicalSpace X]

/-- The set of continuous bounded functions of the spins of a clause: the values `θ t` of the
marks of Section 6.6 lie in it. -/
def ContinuousBoundedMarks (X : Type*) [TopologicalSpace X] : Set (X → ℝ) :=
  {g | Continuous g ∧ ∃ C, ∀ x, |g x| ≤ C}

/-- The evaluation of a continuous mark at a variable spin is jointly measurable (Carathéodory). -/
theorem measurable_uncurry_val_continuousBoundedMarks [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] :
    Measurable (uncurry fun g : ContinuousBoundedMarks X => g.1) :=
  (measurable_uncurry_of_continuous_of_measurable
    (u := fun (x : X) (g : ContinuousBoundedMarks X) => g.1 x) (fun g => g.2.1)
    fun x => (measurable_pi_apply x).comp measurable_subtype_coe).comp measurable_swap

/-- The sup norm of a continuous mark is measurable (it is a supremum over a dense sequence). -/
theorem measurable_iSup_abs_continuousBoundedMarks [TopologicalSpace.SeparableSpace X]
    [Nonempty X] : Measurable fun g : ContinuousBoundedMarks X => ⨆ x, |g.1 x| := by
  have hd := TopologicalSpace.denseRange_denseSeq X
  have : (fun g : ContinuousBoundedMarks X => ⨆ x, |g.1 x|) =
      fun g => ⨆ n, |g.1 (TopologicalSpace.denseSeq X n)| := by
    funext g
    rw [← Dense.ciSup' hd g.2.1.abs]
    exact iSup_range' (fun x => |g.1 x|) _
  rw [this]
  exact Measurable.iSup fun n => continuous_abs.measurable.comp
    ((measurable_pi_apply (TopologicalSpace.denseSeq X n)).comp measurable_subtype_coe)

/-- The sup norm bounds a bounded mark. -/
theorem le_iSup_abs_continuousBoundedMarks (g : ContinuousBoundedMarks X) (x : X) :
    |g.1 x| ≤ ⨆ y, |g.1 y| :=
  le_ciSup (f := fun y => |g.1 y|)
    ⟨g.2.2.choose, by rintro _ ⟨y, rfl⟩; exact g.2.2.choose_spec y⟩ x

end CanonicalMarks

section Comparison

/-- **Integrals of a monotone function of a smaller bound.** If `S' ∘ f ≤ S` and `G` is continuous,
nonnegative and monotone on `[0, ∞)`, then `G ∘ S'` is integrable for the image law `ν.map f` and
its integral is at most that of `G ∘ S` when `G ∘ S` is integrable for `ν`. -/
theorem integrable_and_integral_map_comp_le {M T : Type*} [MeasurableSpace M] [MeasurableSpace T]
    {ν : Measure T} {f : T → M} (hf : Measurable f) {S' : M → ℝ} (hS'm : Measurable S')
    {S : T → ℝ} (hSle : ∀ t, S' (f t) ≤ S t) (hS'0 : ∀ g, 0 ≤ S' g) {G : ℝ → ℝ}
    (hG : Continuous G) (hG0 : ∀ s, 0 ≤ s → 0 ≤ G s) (hGm : ∀ a b, 0 ≤ a → a ≤ b → G a ≤ G b)
    (hint : Integrable (fun t => G (S t)) ν) :
    Integrable (fun g => G (S' g)) (ν.map f) ∧ ∫ g, G (S' g) ∂ν.map f ≤ ∫ t, G (S t) ∂ν := by
  have hm : Measurable fun g => G (S' g) := hG.measurable.comp hS'm
  have hint' : Integrable (fun t => G (S' (f t))) ν :=
    hint.mono' (hm.comp hf).aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (hG0 _ (hS'0 _))]
      exact hGm _ _ (hS'0 _) (hSle t))
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).2 hint', ?_⟩
  rw [integral_map hf.aemeasurable hm.aestronglyMeasurable]
  exact integral_mono hint' hint fun t => hGm _ _ (hS'0 _) (hSle t)

/-- **The recursion of Theorem 6.6.4 is monotone in the constant.** For `0 ≤ c' ≤ c` and
`A(n + 1) = A₀ + c A(n)`, `A(0) = A₀ ≥ 0`, the recursion with the constant `c'` has a solution
`A' ≤ A`. -/
theorem exists_recursion_le {A₀ c c' : ℝ} (hA₀ : 0 ≤ A₀) (hc' : 0 ≤ c') (hcc : c' ≤ c)
    {A : ℕ → ℝ} (h0 : A 0 = A₀) (hA : ∀ n, A (n + 1) = A₀ + c * A n) :
    ∃ A' : ℕ → ℝ, A' 0 = A₀ ∧ (∀ n, A' (n + 1) = A₀ + c' * A' n) ∧ ∀ n, A' n ≤ A n := by
  refine ⟨fun n => Nat.rec A₀ (fun _ a => A₀ + c' * a) n, rfl, fun n => rfl, ?_⟩
  have key : ∀ n, 0 ≤ (Nat.rec A₀ (fun _ a => A₀ + c' * a) n : ℝ) ∧
      (Nat.rec A₀ (fun _ a => A₀ + c' * a) n : ℝ) ≤ A n ∧ 0 ≤ A n := fun n => by
    induction n with
    | zero => exact ⟨hA₀, by rw [h0]; exact le_rfl, by rw [h0]; exact hA₀⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hc : 0 ≤ c := hc'.trans hcc
      rw [hA]
      refine ⟨by positivity, ?_, by positivity⟩
      change A₀ + c' * _ ≤ A₀ + c * A n
      nlinarith [mul_le_mul hcc h2 h1 hc]
  exact fun n => (key n).2.1

end Comparison

end SpinGlasses

namespace SpinGlasses

section CanonicalConstants

variable {M T : Type*} [MeasurableSpace M] [MeasurableSpace T]

/-- **Transfer of the numerical hypotheses of Theorem 6.6.4 to a smaller bound.** If `f : T → M` is
a relabelling of the marks and `S' ∘ f ≤ Sθ`, the numerical hypotheses (6.62), (6.66) and the
recursion for `A` with the bound `Sθ` and the law `ν` give the same hypotheses, and a solution
`A' ≤ A` of the recursion, for the bound `S'` and the law `ν.map f`. -/
theorem canonical_bound_hypotheses {ν : Measure T} [IsProbabilityMeasure ν] {f : T → M}
    (hf : Measurable f) {S' : M → ℝ} (hS'm : Measurable S') {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hS0 : ∀ t, 0 ≤ Sθ t)
    (hSle : ∀ t, S' (f t) ≤ Sθ t) (hS'0 : ∀ g, 0 ≤ S' g)
    (hU : Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν) {q : ℕ} {γ₀ : ℝ≥0} {K : ℝ}
    (hK0 : 0 ≤ K)
    (h610 : 16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1) {A₀ : ℝ}
    (hA₀ : 4 * ((q : ℝ) + 1) ≤ A₀)
    (hA₀' : 2 * K * (∫ t, Real.exp (2 * Sθ t) ∂ν) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
      12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
      2 * (q + 1) * (γ₀ : ℝ) ≤ A₀) {A : ℕ → ℝ} (hA0 : A 0 = A₀)
    (hAs : ∀ n, A (n + 1) = A₀ + 40 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
      (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) * A n) :
    Integrable (fun g => S' g * Real.exp (4 * S' g)) (ν.map f) ∧
    16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ g, S' g * Real.exp (4 * S' g) ∂ν.map f ≤ 1 ∧
    2 * K * (∫ g, Real.exp (2 * S' g) ∂ν.map f) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
      12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
      2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ ∧
    ∃ A' : ℕ → ℝ, A' 0 = A₀ ∧
      (∀ n, A' (n + 1) = A₀ + 40 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ g, S' g * Real.exp (2 * S' g) ∂ν.map f) * A' n) ∧ ∀ n, A' n ≤ A n := by
  have h4 := integrable_and_integral_map_comp_le (G := fun s => s * Real.exp (4 * s)) hf hS'm hSle
    hS'0 (by fun_prop) (fun s hs => by positivity)
    (fun a b ha hab => mul_le_mul hab (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      (ha.trans hab)) hU
  have hE2 : Integrable (fun t => Real.exp (2 * Sθ t)) ν := by
    refine (hU.add (integrable_const (Real.exp 2))).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_or_gt 1 (Sθ t) with h1 | h1
    · have := Real.exp_le_exp.2 (by linarith : 2 * Sθ t ≤ 4 * Sθ t)
      have := le_mul_of_one_le_left (Real.exp_pos (4 * Sθ t)).le h1
      have := Real.exp_pos 2
      simp only [Pi.add_apply]
      linarith
    · have := Real.exp_le_exp.2 (by linarith : 2 * Sθ t ≤ 2)
      have := mul_nonneg (hS0 t) (Real.exp_pos (4 * Sθ t)).le
      simp only [Pi.add_apply]
      linarith
  have hS2 : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν :=
    hU.mono' (by fun_prop) (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (mul_nonneg (hS0 t) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hS0 t])) (hS0 t))
  have h2e := integrable_and_integral_map_comp_le (G := fun s => Real.exp (2 * s)) hf hS'm hSle
    hS'0 (by fun_prop) (fun s _ => (Real.exp_pos _).le)
    (fun a b _ hab => Real.exp_le_exp.2 (by linarith)) hE2
  have h2s := integrable_and_integral_map_comp_le (G := fun s => s * Real.exp (2 * s)) hf hS'm
    hSle hS'0 (by fun_prop) (fun s hs => by positivity)
    (fun a b ha hab => mul_le_mul hab (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      (ha.trans hab)) hS2
  have hC0 : 0 ≤ 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) := by positivity
  have hI' : 0 ≤ ∫ g, S' g * Real.exp (2 * S' g) ∂ν.map f :=
    integral_nonneg fun g => mul_nonneg (hS'0 g) (Real.exp_pos (2 * S' g)).le
  refine ⟨h4.1, le_trans (mul_le_mul_of_nonneg_left h4.2 (by positivity)) h610, ?_, ?_⟩
  · have hK2 : 0 ≤ 2 * K * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2e.2 hK2]
  · exact exists_recursion_le (A₀ := A₀)
      (c := 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν))
      (c' := 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ g, S' g * Real.exp (2 * S' g) ∂ν.map f))
      (by linarith [(by positivity : (0 : ℝ) ≤ 4 * ((q : ℝ) + 1))])
      (mul_nonneg hC0 (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith [h2s.2]) hC0) hA0 hAs

end CanonicalConstants

universe w₁ w₂

section CanonicalModel

variable {q : ℕ} {α : Type*} [TopologicalSpace α] {T : Type*}
  [MeasurableSpace T] {θ : T → (Fin (q + 1) → α) → ℝ}

/-- **The function law form of the symmetry gives the coupling form on the canonical model** of the
continuous bounded marks: `f ↦ f ∘ ψ` preserves the law `ν.map θ`. -/
theorem exists_measurable_map_eq_continuousBoundedMarks (hθ0 : Measurable θ)
    (hθK : ∀ t, θ t ∈ ContinuousBoundedMarks (Fin (q + 1) → α)) (ν : Measure T)
    (hsym : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    (ψ : Equiv.Perm (Fin (q + 1))) :
    ∃ e : ContinuousBoundedMarks (Fin (q + 1) → α) → ContinuousBoundedMarks (Fin (q + 1) → α),
      Measurable e ∧ (ν.map fun t => (⟨θ t, hθK t⟩ : ContinuousBoundedMarks (Fin (q + 1) → α))).map
        e = ν.map (fun t => (⟨θ t, hθK t⟩ : ContinuousBoundedMarks (Fin (q + 1) → α))) ∧
      ∀ g s, (e g).1 s = g.1 (s ∘ ψ) := by
  have hKcl : ∀ ρ : Equiv.Perm (Fin (q + 1)), ∀ g ∈ ContinuousBoundedMarks (Fin (q + 1) → α),
      (fun s => g (s ∘ ρ)) ∈ ContinuousBoundedMarks (Fin (q + 1) → α) :=
    fun ρ g hg => ⟨hg.1.comp (continuous_pi fun j => continuous_apply (ρ j)),
      hg.2.choose, fun s => hg.2.choose_spec _⟩
  obtain ⟨Φ, hΦ, h⟩ := markLawSymmetric_subtype hθ0 _ hKcl hθK hsym ψ
  exact ⟨Φ, hΦ.measurable, hΦ.map_eq, h⟩

end CanonicalModel

/-- **Theorem 6.6.4 (6.152) under the function law form of the symmetry.** As
`exists_continuousSpinCost_le_of_slot_invariant`, with the marks continuous in the spins (the
hypothesis of Section 6.6) and the coupling `hperm` replaced by the invariance
`ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ` of the law of the function-valued mark under the
permutations `ψ` of the slots. -/
theorem exists_continuousSpinCost_le_of_law (q : ℕ) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type w₁} [MeasurableSpace α] [TopologicalSpace α]
      [TopologicalSpace.MetrizableSpace α] [SecondCountableTopology α] [OpensMeasurableSpace α]
      {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin (q + 1) → α) → ℝ},
      (∀ t, Continuous (θ t)) → Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ) →
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
        [∀ (L : Type) [Fintype L],
          TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : L => η))]
        [MeasurableSpace.CountablyGenerated α],
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ A₀ : ℝ, 4 * (q + 1) ≤ A₀ →
      2 * K * (∫ t, Real.exp (2 * Sθ t) ∂ν) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ →
      ∀ A : ℕ → ℝ, A 0 = A₀ →
      (∀ n, A (n + 1) = A₀ + 40 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) * A n) →
      ∀ (n N k : ℕ) (γ : ℝ≥0), γ ≤ γ₀ → q + 1 ≤ N →
        continuousSpinCost η θ ν γ N k ≤ 2 * (1 / 2) ^ n * k + k ^ 3 * A n / N := by
  obtain ⟨K, hK0, hK⟩ := exists_continuousSpinCost_le_of_slot_invariant.{w₁, w₁} q γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ _ _ _ _ T _ θ hθc hθm Sθ hSm hθ ν _ hsym hU η _ _ _ _ _ _ _ h610 A₀ hA₀ hA₀' A hA0 hAs
    n N k γ hγ hN
  have : Nonempty α := nonempty_of_isProbabilityMeasure η
  have hθ0 : Measurable θ :=
    measurable_pi_iff.2 fun x => hθm.comp (measurable_id.prodMk measurable_const)
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary α)
  have hθK : ∀ t, θ t ∈ ContinuousBoundedMarks (Fin (q + 1) → α) := fun t => ⟨hθc t, Sθ t, hθ t⟩
  let f : T → ContinuousBoundedMarks (Fin (q + 1) → α) := fun t => ⟨θ t, hθK t⟩
  have hf : Measurable f := hθ0.subtype_mk
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hjoint := measurable_uncurry_val_continuousBoundedMarks (X := Fin (q + 1) → α)
  have hS'm := measurable_iSup_abs_continuousBoundedMarks (X := Fin (q + 1) → α)
  have hS' : ∀ (g : ContinuousBoundedMarks (Fin (q + 1) → α)) x, |g.1 x| ≤ ⨆ y, |g.1 y| :=
    fun g x => le_iSup_abs_continuousBoundedMarks g x
  have hS'0 : ∀ g : ContinuousBoundedMarks (Fin (q + 1) → α), 0 ≤ ⨆ y, |g.1 y| := fun g =>
    (abs_nonneg _).trans (hS' g fun _ => Classical.arbitrary α)
  obtain ⟨h4, h610', hA₀'', A', h0', hs', hle⟩ := canonical_bound_hypotheses hf hS'm hSm hS0
    (fun t => ciSup_le (hθ t)) hS'0 hU hK0 h610 hA₀ hA₀' hA0 hAs
  rw [continuousSpinCost_comp_marks η hf (fun _ => rfl) hjoint hS' ν γ N k]
  refine (hK hjoint hS'm hS' (ν.map f) (exists_measurable_map_eq_continuousBoundedMarks hθ0 hθK ν
    hsym) h4 η h610' A₀ hA₀ hA₀'' A' h0' hs' n N k γ hγ hN).trans ?_
  gcongr
  exact hle n

/-- **Theorem 6.6.8 (6.165) under the function law form of the symmetry.** As
`exists_coupling_siteDensities_le_of_slot_invariant`, with the marks continuous in the spins and the
coupling `hperm` replaced by the invariance `ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ`. -/
theorem exists_coupling_siteDensities_le_of_law (q : ℕ) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type w₁} [MeasurableSpace α] [TopologicalSpace α]
      [TopologicalSpace.MetrizableSpace α] [SecondCountableTopology α] [OpensMeasurableSpace α]
      {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin (q + 1) → α) → ℝ},
      (∀ t, Continuous (θ t)) → Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ) →
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
        [∀ (L : Type) [Fintype L],
          TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : L => η))]
        [MeasurableSpace.CountablyGenerated α],
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ A₀ : ℝ, 4 * (q + 1) ≤ A₀ →
      2 * K * (∫ t, Real.exp (2 * Sθ t) ∂ν) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ →
      ∀ A : ℕ → ℝ, A 0 = A₀ →
      (∀ n, A (n + 1) = A₀ + 40 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) * A n) →
      ∀ (n N k : ℕ) (γ : ℝ≥0), γ ≤ γ₀ → q + 1 ≤ N →
      ∀ {ι : Type} [Fintype ι] [LinearOrder ι], Fintype.card ι = N → ∀ lam : ℝ≥0,
      (lam : ℝ) * (N - 1).choose q = γ → ∀ s : Finset ι, s.card ≤ k →
      ∀ {μ : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μ],
      μ {f | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1 → continuousSpinOperator η θ ν γ μ = μ →
      ∀ ε : ℝ, 0 < ε →
        ∃ π : Measure ((ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η)),
          π.fst = siteDensityLaw η θ ν lam ι ∧ π.snd = Measure.pi (fun _ : ι => μ) ∧
          ∫⁻ p, ∑ i ∈ s, edist (p.1 i) (p.2 i) ∂π ≤
            ENNReal.ofReal (2 * (1 / 2) ^ n * k + k ^ 3 * A n / N + ε) := by
  obtain ⟨K, hK0, hK⟩ := exists_coupling_siteDensities_le_of_slot_invariant.{w₁, w₁} q γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ _ _ _ _ T _ θ hθc hθm Sθ hSm hθ ν _ hsym hU η _ _ _ _ _ _ _ h610 A₀ hA₀ hA₀' A hA0 hAs
    n N k γ hγ hN ι _ _ hι lam hlam s hs μ _ hμ hfix ε hε
  have : Nonempty α := nonempty_of_isProbabilityMeasure η
  have hθ0 : Measurable θ :=
    measurable_pi_iff.2 fun x => hθm.comp (measurable_id.prodMk measurable_const)
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary α)
  have hθK : ∀ t, θ t ∈ ContinuousBoundedMarks (Fin (q + 1) → α) := fun t => ⟨hθc t, Sθ t, hθ t⟩
  let f : T → ContinuousBoundedMarks (Fin (q + 1) → α) := fun t => ⟨θ t, hθK t⟩
  have hf : Measurable f := hθ0.subtype_mk
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hjoint := measurable_uncurry_val_continuousBoundedMarks (X := Fin (q + 1) → α)
  have hS'm := measurable_iSup_abs_continuousBoundedMarks (X := Fin (q + 1) → α)
  have hS' : ∀ (g : ContinuousBoundedMarks (Fin (q + 1) → α)) x, |g.1 x| ≤ ⨆ y, |g.1 y| :=
    fun g x => le_iSup_abs_continuousBoundedMarks g x
  have hS'0 : ∀ g : ContinuousBoundedMarks (Fin (q + 1) → α), 0 ≤ ⨆ y, |g.1 y| := fun g =>
    (abs_nonneg _).trans (hS' g fun _ => Classical.arbitrary α)
  obtain ⟨h4, h610', hA₀'', A', h0', hs', hle⟩ := canonical_bound_hypotheses hf hS'm hSm hS0
    (fun t => ciSup_le (hθ t)) hS'0 hU hK0 h610 hA₀ hA₀' hA0 hAs
  rw [continuousSpinOperator_comp_marks η hf (fun _ => rfl) hjoint hS' ν γ μ hμ] at hfix
  obtain ⟨π, h1, h2, h3⟩ := hK hjoint hS'm hS' (ν.map f)
    (exists_measurable_map_eq_continuousBoundedMarks hθ0 hθK ν hsym) h4 η h610' A₀ hA₀ hA₀''
    A' h0' hs' n N k γ hγ hN hι lam hlam s hs hμ hfix ε hε
  refine ⟨π, by rwa [siteDensityLaw_comp_marks η hf (fun _ => rfl) hjoint hS' ν lam ι], h2,
    h3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr
  exact hle n

end SpinGlasses
