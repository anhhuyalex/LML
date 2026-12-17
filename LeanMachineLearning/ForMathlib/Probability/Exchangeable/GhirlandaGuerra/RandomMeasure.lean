/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PiCountable
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.SupportDiagonal
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapSupport
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.IntegralCompProd
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Random measures whose overlaps satisfy the Ghirlanda–Guerra identities

Let `G ω` be a random probability measure on a space `X`, and let `σ 0, σ 1, …` be an i.i.d. sample
from it.  A measurable function `K : X → X → E` gives the array `R l l' = K (σ l) (σ l')`.  If `X`
is a Hilbert space and `K` the scalar product, `R` is the Gram matrix of the sample, Eq. (2.105) in
[Panchenko, 2013].  This file translates properties of the law of `R` into properties of `G`.

## Main declarations

* `ProbabilityTheory.integral_map_bind_infinitePi_comp`,
  `ProbabilityTheory.integral_map_bind_infinitePi`: averages over the array are averages over finite
  samples from `G`.
* `ProbabilityTheory.integral_pi_option_mul_sum_sub_eq`,
  `ProbabilityTheory.integral_pi_ghirlandaGuerra_defect_eq`: the defect in the Ghirlanda–Guerra
  identities as a replica average.
* `ProbabilityTheory.integral_map_bind_infinitePi_eq_tsum`: the same average as a series, for a
  countable space.
* `ProbabilityTheory.ae_apply_zero_one_mem_iff`: a property of `R 0 1` holds almost surely if and
  only if it holds for `G ω`-almost all pairs of points, for almost every `ω` (Lemma 2.7 (b)).
* `ProbabilityTheory.GhirlandaGuerra.ae_ae_measure_ne_zero`: if `R 0 1 ∈ A` with positive
  probability then, for almost every `ω` and `G ω`-almost every `x`, `G ω {y | K x y ∈ A} > 0`
  (Lemma 2.7 (a)).
* `ProbabilityTheory.GhirlandaGuerra.ae_ae_apply_self_eq`: for a continuous positive semidefinite
  kernel `K`, the value `K x x` is almost surely the largest overlap (Theorem 2.15).
* `ProbabilityTheory.GhirlandaGuerra.ae_ae_ae_apply_nonneg`: the positivity principle for such a
  kernel (Theorem 2.16).
* `ProbabilityTheory.GhirlandaGuerra.exists_isGreatest_support_and_ae_ae_norm_sq_eq`,
  `ProbabilityTheory.GhirlandaGuerra.ae_ae_ae_inner_nonneg`: Theorems 2.15 and 2.16 as in the book,
  for a random measure on a ball of a Hilbert space.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.4.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

section Kernel

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
  {P : Measure Ω} {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)] {K : X → X → E}
  {Λ : Measure (ℕ → ℕ → E)}

/-- The law of the array of a sample from a random probability measure is a probability measure. -/
theorem isProbabilityMeasure_of_eq_map_bind [IsProbabilityMeasure P] (hG : Measurable G)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) : IsProbabilityMeasure Λ := by
  have := isProbabilityMeasure_bind (Measure.measurable_infinitePi_const (ι := ℕ) hG).aemeasurable
    (ae_of_all P fun ω => inferInstance)
  rw [hΛ]
  infer_instance

/-- The average of a function of the entries of the array with indices in the image of an injective
map `e : S → ι`, for a finite set `S`, is the average, over `ω`, of its average over a sample from
`G ω` indexed by `S`. The function has to be bounded only on the values of `K`. -/
theorem integral_map_bind_infinitePi_comp [IsFiniteMeasure P] (hG : Measurable G)
    (hK : Measurable (uncurry K)) {ι S : Type*} [Fintype S] {e : S → ι} (he : Injective e)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (S → S → E) → F}
    (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ σ : S → X, ‖g fun l l' => K (σ l) (σ l')‖ ≤ C) :
    ∫ R, g (fun l l' => R (e l) (e l')) ∂((P.bind fun ω => Measure.infinitePi fun _ : ι => G ω).map
        fun σ l l' => K (σ l) (σ l')) =
      ∫ ω, ∫ σ, g (fun l l' => K (σ l) (σ l')) ∂Measure.pi (fun _ : S => G ω) ∂P := by
  let κ : Kernel Ω (ι → X) :=
    ⟨fun ω => Measure.infinitePi fun _ : ι => G ω, Measure.measurable_infinitePi_const hG⟩
  have : IsMarkovKernel κ :=
    ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩
  have hm : StronglyMeasurable fun σ : S → X => g fun l l' => K (σ l) (σ l') :=
    hg.comp_measurable (measurable_array_of_uncurry hK)
  have hpre : Measurable fun (σ : ι → X) (i : S) => σ (e i) := by fun_prop
  have hg' : StronglyMeasurable fun R : ι → ι → E => g fun l l' => R (e l) (e l') :=
    hg.comp_measurable (g := fun (R : ι → ι → E) (l l' : S) => R (e l) (e l')) (by fun_prop)
  rw [integral_map (measurable_array_of_uncurry hK).aemeasurable hg'.aestronglyMeasurable]
  refine (Measure.integral_comp (μ := P) (κ := κ)
    (f := fun σ => g fun l l' : S => K (σ (e l)) (σ (e l'))) ?_).trans ?_
  · exact Integrable.of_bound (hm.comp_measurable hpre).aestronglyMeasurable C
      (ae_of_all _ fun σ => hC _)
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact (Measure.measurePreserving_restrict_infinitePi (G ω) he).hasLaw.integral_comp
      (f := fun σ : S → X => g fun l l' => K (σ l) (σ l')) hm.aestronglyMeasurable

/-- The average of a function of finitely many entries of the array is the average, over `ω`, of its
average over a finite sample from `G ω`. -/
theorem integral_map_bind_infinitePi [IsFiniteMeasure P] (hG : Measurable G)
    (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {g : (Fin m → Fin m → E) → F} (hg : StronglyMeasurable g) {C : ℝ}
    (hC : ∀ σ : Fin m → X, ‖g fun l l' => K (σ l) (σ l')‖ ≤ C) :
    ∫ R, g (fun l l' => R l l') ∂Λ =
      ∫ ω, ∫ σ, g (fun l l' => K (σ l) (σ l')) ∂Measure.pi (fun _ : Fin m => G ω) ∂P := by
  rw [hΛ, integral_map_bind_infinitePi_comp hG hK Fin.val_injective hg hC]

/-- **The defect in the Ghirlanda–Guerra identities as a replica average.**  Let `σ` be a sample of
`n + 1` points from `G ω`, with the last one called `none`.  The average of
`f (∑_{l ≠ j} ψ (K (σ j) (σ l)) - n ψ (K (σ j) (σ none)))`, where `f` depends on the other entries,
is the part `∑_{l ≠ j} 𝔼[f ψ(R j l)] - n 𝔼[f ψ(R j n)]` of the identities for the law `Λ`. -/
theorem integral_pi_option_mul_sum_sub_eq [IsFiniteMeasure P] (hG : Measurable G)
    (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) {n : ℕ} (j : Fin n)
    {f : ({p : Fin n × Fin n // p.1 ≠ p.2} → E) → ℝ} {ψ : E → ℝ} (hf : Measurable f)
    (hψ : Measurable ψ) {C D : ℝ} (hC : ∀ σ : Fin n → X, |f fun q => K (σ q.1.1) (σ q.1.2)| ≤ C)
    (hD : ∀ x y, |ψ (K x y)| ≤ D) :
    ∫ ω, ∫ σ, f (fun q => K (σ (some q.1.1)) (σ (some q.1.2))) *
        (∑ l ∈ Finset.univ.erase j, ψ (K (σ (some j)) (σ (some l))) -
          n * ψ (K (σ (some j)) (σ none))) ∂Measure.pi (fun _ : Option (Fin n) => G ω) ∂P =
      ∑ l ∈ Finset.univ.erase j, ∫ R, f offDiag[n, R] * ψ (R j l) ∂Λ -
        n * ∫ R, f offDiag[n, R] * ψ (R j n) ∂Λ := by
  let κ : Kernel Ω (ℕ → X) :=
    ⟨fun ω => Measure.infinitePi fun _ : ℕ => G ω, Measure.measurable_infinitePi_const hG⟩
  have : IsMarkovKernel κ :=
    ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩
  have : IsFiniteMeasure (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω) :=
    inferInstanceAs (IsFiniteMeasure (P.bind κ))
  have hint : ∀ l : ℕ, Integrable (fun R => f offDiag[n, R] * ψ (R j l)) Λ := fun l => by
    rw [hΛ, integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      (measurable_array_of_uncurry hK).aemeasurable]
    refine .of_bound (Measurable.aestronglyMeasurable (((by fun_prop :
      Measurable fun R : ℕ → ℕ → E => f offDiag[n, R] * ψ (R j l))).comp
        (measurable_array_of_uncurry hK))) (C * D) (ae_of_all _ fun σ => ?_)
    rw [Real.norm_eq_abs, comp_apply, abs_mul]
    exact mul_le_mul (hC fun l => σ l) (hD _ _) (abs_nonneg _) ((abs_nonneg _).trans
      (hC fun l => σ l))
  have he : Injective fun o : Option (Fin n) => o.elim n Fin.val := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h b.2.ne'
    · exact absurd h a.2.ne
    · exact congrArg some (Fin.ext h)
  have key := integral_map_bind_infinitePi_comp (P := P) hG hK he (g := fun A =>
    f (fun q => A (some q.1.1) (some q.1.2)) * (∑ l ∈ Finset.univ.erase j, ψ (A (some j) (some l)) -
      n * ψ (A (some j) none))) (Measurable.stronglyMeasurable (by fun_prop))
      (C := C * (∑ l ∈ Finset.univ.erase j, D + n * D)) fun σ => by
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hC fun l => σ (some l)) ((abs_sub _ _).trans (add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => hD _ _)) ?_))
      (abs_nonneg _) ((abs_nonneg _).trans
        (hC fun l => σ (some l)))
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hD _ _) n.cast_nonneg
  rw [← key, ← hΛ]
  have hsum : Integrable (fun R => ∑ l ∈ Finset.univ.erase j, f offDiag[n, R] * ψ (R j l)) Λ :=
    integrable_finsetSum _ fun l _ => hint l
  calc ∫ R, f offDiag[n, R] * (∑ l ∈ Finset.univ.erase j, ψ (R j l) - n * ψ (R j n)) ∂Λ =
        ∫ R, ∑ l ∈ Finset.univ.erase j, f offDiag[n, R] * ψ (R j l) -
          n * (f offDiag[n, R] * ψ (R j n)) ∂Λ := by
        simp only [mul_sub, Finset.mul_sum, mul_left_comm]
    _ = _ := by
        rw [integral_sub hsum ((hint n).const_mul n), integral_const_mul]
        exact congrArg (· - _) (integral_finsetSum _ fun l _ => hint l)

/-- **The complete defect in the Ghirlanda–Guerra identities as a replica average.**  The left-hand
side is the expression which Gaussian integration by parts produces; the right-hand side is the
difference, up to the sign, of the two sides of the identity for `f` and `ψ`. -/
theorem integral_pi_ghirlandaGuerra_defect_eq [IsFiniteMeasure P] (hG : Measurable G)
    (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) {n : ℕ} (j : Fin n)
    {f : ({p : Fin n × Fin n // p.1 ≠ p.2} → E) → ℝ} {ψ : E → ℝ} (hf : Measurable f)
    (hψ : Measurable ψ) {C D : ℝ} (hC : ∀ σ : Fin n → X, |f fun q => K (σ q.1.1) (σ q.1.2)| ≤ C)
    (hD : ∀ x y, |ψ (K x y)| ≤ D) :
    (∫ ω, ∫ σ, f (fun q => K (σ (some q.1.1)) (σ (some q.1.2))) *
        (∑ l ∈ Finset.univ.erase j, ψ (K (σ (some j)) (σ (some l))) -
          n * ψ (K (σ (some j)) (σ none))) ∂Measure.pi (fun _ : Option (Fin n) => G ω) ∂P) +
      (∫ ω, ∫ σ, f (fun q => K (σ q.1.1) (σ q.1.2)) ∂Measure.pi (fun _ : Fin n => G ω) ∂P) *
        ∫ ω, ∫ σ, ψ (K (σ 0) (σ 1)) ∂Measure.pi (fun _ : Fin 2 => G ω) ∂P =
      -(n * ∫ R, f offDiag[n, R] * ψ (R j n) ∂Λ -
        ((∫ R, f offDiag[n, R] ∂Λ) * (∫ R, ψ (R 0 1) ∂Λ) +
          ∑ l ∈ Finset.univ.erase j, ∫ R, f offDiag[n, R] * ψ (R j l) ∂Λ)) := by
  have h1 := integral_map_bind_infinitePi hG hK hΛ (m := n)
    (g := fun R => f fun q => R q.1.1 q.1.2) (Measurable.stronglyMeasurable (by fun_prop)) hC
  have h2 := integral_map_bind_infinitePi hG hK hΛ (m := 2) (g := fun R => ψ (R 0 1))
    (Measurable.stronglyMeasurable (by fun_prop)) (C := D) fun σ => hD _ _
  rw [integral_pi_option_mul_sum_sub_eq hG hK hΛ j hf hψ hC hD, ← h1, ← h2]
  simp only [Fin.val_zero, Fin.val_one]
  ring

/-- For a random measure on a countable space the average of a function of finitely many entries of
the array is a series, with the products of the masses of the points as weights. -/
theorem integral_map_bind_infinitePi_eq_tsum [Countable X] [MeasurableSingletonClass X]
    [IsFiniteMeasure P] (hG : Measurable G) (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {m : ℕ} {g : (Fin m → Fin m → E) → F} (hg : StronglyMeasurable g)
    {C : ℝ} (hC : ∀ σ : Fin m → X, ‖g fun l l' => K (σ l) (σ l')‖ ≤ C) :
    ∫ R, g (fun l l' => R l l') ∂Λ =
      ∫ ω, ∑' τ : Fin m → X, (∏ l, (G ω).real {τ l}) • g (fun l l' => K (τ l) (τ l')) ∂P := by
  simp_rw [integral_map_bind_infinitePi hG hK hΛ hg hC, integral_pi_eq_tsum]

/-- The law of the array of a sample from a random measure does not change if a part of the sample
is selected. -/
theorem map_comp_injective_of_eq_map_bind (hG : Measurable G) (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) {b : ℕ → ℕ} (hb : Injective b) :
    Λ.map (fun R l l' => R (b l) (b l')) = Λ := by
  rw [hΛ]
  exact (Measure.measurePreserving_array_comp
    (Measure.measurePreserving_comp_bind_infinitePi hG hb) (measurable_array_of_uncurry hK)
      (measurable_array_of_uncurry hK) fun σ l l' => rfl).map_eq

/-- All entries off the diagonal of the array of a sample have the same law. -/
theorem measure_apply_mem_eq_of_eq_map_bind (hG : Measurable G) (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) {i j : ℕ} (hij : i ≠ j) {A : Set E} (hA : MeasurableSet A) :
    Λ {R | R i j ∈ A} = Λ {R | R 0 1 ∈ A} := by
  let b : ℕ → ℕ := fun m => if m = 0 then i else if m = 1 then j else m + i + j
  have hb : Injective b := fun m m' h => by
    simp only [b] at h
    split_ifs at h <;> omega
  conv_rhs => rw [← map_comp_injective_of_eq_map_bind hG hK hΛ hb]
  exact (Measure.map_apply (f := fun (R : ℕ → ℕ → E) l l' => R (b l) (b l')) (by fun_prop)
    ((show Measurable fun R : ℕ → ℕ → E => R 0 1 by fun_prop) hA)).symm

omit [∀ ω, IsProbabilityMeasure (G ω)] in
/-- The array of a sample is symmetric if the kernel is. -/
theorem ae_symm_of_eq_map_bind [MeasurableEq E] (hK : Measurable (uncurry K))
    (hsymm : ∀ x y, K x y = K y x)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) : ∀ᵐ R ∂Λ, ∀ l l', R l l' = R l' l := by
  rw [hΛ, ae_all_iff]
  intro l
  rw [ae_all_iff]
  intro l'
  refine (ae_map_iff (measurable_array_of_uncurry hK).aemeasurable
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2 (ae_of_all _ fun σ => hsymm _ _)

/-- **Lemma 2.7 (b) (Panchenko), as an equivalence.**  The overlap `R 0 1` is almost surely in `A`
if and only if, for almost every `ω`, `K x y ∈ A` for `G ω`-almost every `x` and `y`. -/
theorem ae_apply_zero_one_mem_iff (hG : Measurable G) (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun s l l' => K (s l) (s l')) {A : Set E} (hA : MeasurableSet A) :
    (∀ᵐ R ∂Λ, R 0 1 ∈ A) ↔ ∀ᵐ ω ∂P, ∀ᵐ x ∂G ω, ∀ᵐ y ∂G ω, K x y ∈ A := by
  have hm := Measure.measurable_infinitePi_const (ι := ℕ) hG
  have hA' : MeasurableSet {R : ℕ → ℕ → E | R 0 1 ∈ A} :=
    (show Measurable fun R : ℕ → ℕ → E => R 0 1 by fun_prop) hA
  have hA'' := measurable_array_of_uncurry (ι := ℕ) hK hA'
  rw [hΛ, ae_map_iff (measurable_array_of_uncurry hK).aemeasurable hA']
  refine (Measure.ae_comp_iff (κ := ⟨_, hm⟩) hA'').trans (eventually_congr (.of_forall fun ω => ?_))
  have hp := measurePreserving_eval_pair_infinitePi (fun _ : ℕ => G ω) zero_ne_one
  rw [← Measure.ae_prod_iff_ae_ae (p := fun p : X × X => K p.1 p.2 ∈ A) (hK hA), ← hp.map_eq]
  exact (ae_map_iff (p := fun p : X × X => K p.1 p.2 ∈ A) hp.measurable.aemeasurable (hK hA)).symm

/-- If `K x x ∈ A` for almost every `ω` and `G ω`-almost every `x`, then all diagonal entries of the
array of a sample are almost surely in `A`. -/
theorem ae_forall_apply_self_mem_of_ae_ae (hG : Measurable G) (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) {A : Set E} (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂P, ∀ᵐ x ∂G ω, K x x ∈ A) : ∀ᵐ R ∂Λ, ∀ l, R l l ∈ A := by
  rw [hΛ, ae_map_iff (measurable_array_of_uncurry hK).aemeasurable]
  · exact Measure.ae_bind_infinitePi_forall_mem (ι := ℕ) hG (A := {x | K x x ∈ A})
      ((hK.comp (measurable_id.prodMk measurable_id)) hA) h
  · simp only [Set.ofPred_forall]
    exact .iInter fun l => (show Measurable fun R : ℕ → ℕ → E => R l l by fun_prop) hA

/-- **Lemma 2.7 (a) (Panchenko).**  Let `R l l' = K (σ l) (σ l')` for a sample `σ` from the random
measure `G`, and suppose that the law of `R` satisfies the Ghirlanda–Guerra identities.  If
`R 0 1 ∈ A` has positive probability then, for almost every `ω` and `G ω`-almost every `x`, the set
of the points `y` with `K x y ∈ A` has positive `G ω`-measure. -/
theorem GhirlandaGuerra.ae_ae_measure_ne_zero [IsProbabilityMeasure P] (hG : Measurable G)
    (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) (h : GhirlandaGuerra Λ) {A : Set E} (hA : MeasurableSet A)
    (hpos : Λ {R | R 0 1 ∈ A} ≠ 0) : ∀ᵐ ω ∂P, ∀ᵐ x ∂G ω, G ω {y | K x y ∈ A} ≠ 0 := by
  have hGm := Measure.measurable_infinitePi_const (ι := ℕ) hG
  have hR := measurable_array_of_uncurry (ι := ℕ) hK
  have := isProbabilityMeasure_of_eq_map_bind hG hΛ
  have hex := h.ae_exists_mem hA hpos
  rw [hΛ] at hex
  filter_upwards [Measure.ae_ae_of_ae_bind hGm.aemeasurable
    (ae_of_ae_map hR.aemeasurable hex)] with ω hω
  let N : Set X := {x | G ω {y | K x y ∈ A} = 0}
  have hN : MeasurableSet N :=
    measurable_measure_prodMk_left (hK hA) (measurableSet_singleton 0)
  have hk : ∀ k : ℕ, ∀ᵐ σ ∂Measure.infinitePi fun _ : ℕ => G ω,
      ¬(σ 0 ∈ N ∧ K (σ 0) (σ (k + 1)) ∈ A) := fun k => by
    have hp := measurePreserving_eval_pair_infinitePi (fun _ : ℕ => G ω) (Nat.succ_ne_zero k).symm
    have hB : MeasurableSet {p : X × X | p.1 ∈ N ∧ K p.1 p.2 ∈ A} :=
      (measurable_fst hN).inter (hK hA)
    refine hp.quasiMeasurePreserving.ae (p := fun p : X × X => ¬(p.1 ∈ N ∧ K p.1 p.2 ∈ A)) ?_
    rw [ae_iff]
    simp only [not_not]
    refine (Measure.measure_prod_null hB).2 (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ N
    · exact measure_mono_null (fun y hy => hy.2) hx
    · refine (congrArg _ (Set.eq_empty_of_forall_notMem fun y hy => ?_)).trans measure_empty
      exact hx hy.1
  have h0 : ∀ᵐ σ ∂Measure.infinitePi fun _ : ℕ => G ω, σ 0 ∈ Nᶜ := by
    filter_upwards [hω, ae_all_iff.2 hk] with σ ⟨k, hkA⟩ hσ hσN
    exact hσ k ⟨hσN, hkA⟩
  have hl := hasLaw_eval_infinitePi (fun _ : ℕ => G ω) 0
  have := (ae_map_iff hl.aemeasurable hN.compl).2 h0
  rwa [hl.map_eq] at this

end Kernel

section PosSemidef

variable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)] {K : X → X → ℝ} {Λ : Measure (ℕ → ℕ → ℝ)}

/-- **The self-overlaps are constant**, for a continuous positive semidefinite kernel (Panchenko,
Theorem 2.15, where `K` is the scalar product of a Hilbert space).  Let `R l l' = K (σ l) (σ l')`
for an i.i.d. sample `σ` from the random probability measure `G`, and suppose that the law of `R`
satisfies the Ghirlanda–Guerra identities.  If `q` is the largest point in the support of the law of
`R 0 1`, then `K x x = q` for almost every `ω` and `G ω`-almost every `x`. -/
theorem GhirlandaGuerra.ae_ae_apply_self_eq (hG : Measurable G) (hK : Continuous (uncurry K))
    (hpsd : ∀ (k : ℕ) (x : Fin k → X), (Matrix.of fun i j => K (x i) (x j)).PosSemidef)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) (h : GhirlandaGuerra Λ) {q : ℝ}
    (hq : IsGreatest (Λ.map fun R => R 0 1).support q) : ∀ᵐ ω ∂P, ∀ᵐ x ∂G ω, K x x = q := by
  have hev : Measurable fun R : ℕ → ℕ → ℝ => R 0 1 := by fun_prop
  have hle : ∀ᵐ R ∂Λ, R 0 1 ∈ Iic q := ae_of_ae_map hev.aemeasurable
    (Filter.mem_of_superset Measure.support_mem_ae fun x hx => hq.2 hx)
  have hge : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᵐ x ∂G ω,
      G ω {y | K x y ∈ Ioi (q - 1 / ((m : ℝ) + 1))} ≠ 0 := fun m => by
    refine h.ae_ae_measure_ne_zero hG hK.measurable hΛ measurableSet_Ioi ?_
    have := Measure.mem_support_iff_forall q |>.1 hq.1 (Ioi (q - 1 / ((m : ℝ) + 1)))
      (Ioi_mem_nhds (sub_lt_self q (by positivity)))
    rw [Measure.map_apply hev measurableSet_Ioi] at this
    exact this.ne'
  filter_upwards [(ae_apply_zero_one_mem_iff hG hK.measurable hΛ measurableSet_Iic).1 hle,
    ae_all_iff.2 hge] with ω hω hωge
  have hdiag : ∀ᵐ x ∂G ω, K x x ≤ q := ae_apply_self_mem_of_ae_ae_mem hK isClosed_Iic hω
  filter_upwards [hdiag, ae_all_iff.2 hωge] with x hx hxge
  refine hx.antisymm (not_lt.1 fun hlt => ?_)
  -- otherwise `K x y ≤ √(K x x * q) < q` for almost every `y`
  have hx0 : 0 ≤ K x x := (hpsd 1 fun _ => x).diag_nonneg (i := 0)
  have hlt' : √(K x x * q) < q := by
    rw [Real.sqrt_lt' (hx0.trans_lt hlt), sq]
    exact mul_lt_mul_of_pos_right hlt (hx0.trans_lt hlt)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt')
  refine hxge m (measure_eq_zero_iff_ae_notMem.2 (hdiag.mono fun y hy hxy => ?_))
  have h1 : K x y ≤ √(K x x * q) := Real.le_sqrt_of_sq_le
    (((hpsd 2 ![x, y]).sq_apply_le 0 1).trans (mul_le_mul_of_nonneg_left hy hx0))
  have h2 : q - 1 / ((m : ℝ) + 1) < K x y := hxy
  linarith

/-- **Theorem 2.15 (Panchenko) for overlaps bounded above.**  If `R 0 1 ≤ C` almost surely, the
support of the law of `R 0 1` has a largest point `q`, and `K x x = q` almost surely. -/
theorem GhirlandaGuerra.exists_isGreatest_support_and_ae_ae_apply_self_eq (hG : Measurable G)
    (hK : Continuous (uncurry K))
    (hpsd : ∀ (k : ℕ) (x : Fin k → X), (Matrix.of fun i j => K (x i) (x j)).PosSemidef)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) (h : GhirlandaGuerra Λ) {C : ℝ} (hC : ∀ᵐ R ∂Λ, R 0 1 ≤ C) :
    ∃ q, IsGreatest (Λ.map fun R => R 0 1).support q ∧ ∀ᵐ ω ∂P, ∀ᵐ x ∂G ω, K x x = q := by
  have hev : Measurable fun R : ℕ → ℕ → ℝ => R 0 1 := by fun_prop
  have := isProbabilityMeasure_of_eq_map_bind hG hΛ
  have hsub : (Λ.map fun R => R 0 1).support ⊆ Iic C :=
    Measure.support_subset_of_isClosed isClosed_Iic
      ((ae_map_iff hev.aemeasurable measurableSet_Iic).2 hC)
  have hq := Measure.isClosed_support.isGreatest_csSup
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero (Λ.map fun R => R 0 1)))
    ⟨C, fun x hx => hsub hx⟩
  exact ⟨_, hq, h.ae_ae_apply_self_eq hG hK hpsd hΛ hq⟩

/-- **Talagrand's positivity principle for random measures** and a continuous positive semidefinite
kernel (Panchenko, Theorem 2.16, where `K` is the scalar product of a Hilbert space).  Only an upper
bound on `R 0 1` is assumed: by Theorem 2.15 it bounds the diagonal. -/
theorem GhirlandaGuerra.ae_ae_ae_apply_nonneg (hG : Measurable G) (hK : Continuous (uncurry K))
    (hpsd : ∀ (k : ℕ) (x : Fin k → X), (Matrix.of fun i j => K (x i) (x j)).PosSemidef)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) (h : GhirlandaGuerra Λ) {C : ℝ} (hC : ∀ᵐ R ∂Λ, R 0 1 ≤ C) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂G ω, ∀ᵐ y ∂G ω, 0 ≤ K x y := by
  have := isProbabilityMeasure_of_eq_map_bind hG hΛ
  have hR := (measurable_array_of_uncurry (ι := ℕ) hK.measurable).aemeasurable (μ :=
    P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω)
  obtain ⟨q, -, hq⟩ :=
    h.exists_isGreatest_support_and_ae_ae_apply_self_eq hG hK hpsd hΛ hC
  have hdiag : Measurable fun x => K x x := hK.measurable.comp (measurable_id.prodMk measurable_id)
  refine (ae_apply_zero_one_mem_iff hG hK.measurable hΛ measurableSet_Ici).1
    (h.ae_nonneg (C := q) ?_ ?_)
  · rw [hΛ, ae_map_iff hR]
    · exact ae_of_all _ fun σ k => hpsd k fun l => σ l
    · simp_rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun k =>
        (isClosed_setOfPred_posSemidef.preimage ?_).measurableSet
      fun_prop
  · rw [hΛ, ae_map_iff hR]
    · exact Measure.ae_bind_infinitePi_forall_mem (ι := ℕ) hG
        (measurableSet_le hdiag measurable_const) (hq.mono fun ω hω => hω.mono fun x hx => hx.le)
    · simp_rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun l => measurableSet_le (by fun_prop) measurable_const

end PosSemidef

section Hilbert

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : Ω → Measure H} [∀ ω, IsProbabilityMeasure (G ω)]
  {Λ : Measure (ℕ → ℕ → ℝ)}

omit [IsProbabilityMeasure P] in
/-- If `G ω` is carried by the ball of radius `C`, almost surely all scalar products of the sample
are at most `C ^ 2` in absolute value. -/
theorem ae_forall_abs_le_sq_of_ae_ae_norm_le (hG : Measurable G)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => ⟪σ l, σ l'⟫) {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ᵐ σ ∂G ω, ‖σ‖ ≤ C) :
    ∀ᵐ R ∂Λ, ∀ l l', |R l l'| ≤ C ^ 2 := by
  have hK : Measurable (uncurry fun x y : H => ⟪x, y⟫) := by fun_prop
  rw [hΛ, ae_map_iff (measurable_array_of_uncurry hK).aemeasurable]
  · filter_upwards [Measure.ae_bind_infinitePi_forall_mem (ι := ℕ) hG
      (measurableSet_le measurable_norm measurable_const) hC] with σ hσ l l'
    rw [sq]
    exact (abs_real_inner_le_norm (σ l) (σ l')).trans
      (mul_le_mul (hσ l) (hσ l') (norm_nonneg _) ((norm_nonneg _).trans (hσ l)))
  · simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun l' =>
      measurableSet_le (by fun_prop) measurable_const

/-- **Theorem 2.15 (Panchenko).**  Let `G` be a random probability measure on a separable Hilbert
space, carried by a ball, and suppose that the Gram matrix `R l l' = ⟪σ l, σ l'⟫` of an i.i.d.
sample from `G` satisfies the Ghirlanda–Guerra identities.  Then `G ω` is carried by the sphere
`‖σ‖ ^ 2 = q` for almost every `ω`, where `q` is the largest point of the support of the law of
`R 0 1`. -/
theorem GhirlandaGuerra.exists_isGreatest_support_and_ae_ae_norm_sq_eq (hG : Measurable G)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => ⟪σ l, σ l'⟫) (h : GhirlandaGuerra Λ) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ᵐ σ ∂G ω, ‖σ‖ ≤ C) :
    ∃ q, IsGreatest (Λ.map fun R => R 0 1).support q ∧ ∀ᵐ ω ∂P, ∀ᵐ σ ∂G ω, ‖σ‖ ^ 2 = q := by
  simpa only [real_inner_self_eq_norm_sq] using
    h.exists_isGreatest_support_and_ae_ae_apply_self_eq hG (K := fun x y => ⟪x, y⟫)
      (by fun_prop) (fun k x => Matrix.posSemidef_gram ℝ x) hΛ
      ((ae_forall_abs_le_sq_of_ae_ae_norm_le hG hΛ hC).mono fun R hR => (abs_le.1 (hR 0 1)).2)

/-- **Talagrand's positivity principle for random measures** (Panchenko, Theorem 2.16).  Under the
assumptions of Theorem 2.15, `0 ≤ ⟪σ, τ⟫` for almost every `ω` and `G ω`-almost all `σ` and `τ`. -/
theorem GhirlandaGuerra.ae_ae_ae_inner_nonneg (hG : Measurable G)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => ⟪σ l, σ l'⟫) (h : GhirlandaGuerra Λ) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ᵐ σ ∂G ω, ‖σ‖ ≤ C) : ∀ᵐ ω ∂P, ∀ᵐ σ ∂G ω, ∀ᵐ τ ∂G ω, 0 ≤ ⟪σ, τ⟫ :=
  h.ae_ae_ae_apply_nonneg hG (by fun_prop) (fun k x => Matrix.posSemidef_gram ℝ x) hΛ
    ((ae_forall_abs_le_sq_of_ae_ae_norm_le hG hΛ hC).mono fun R hR => (abs_le.1 (hR 0 1)).2)

end Hilbert

end ProbabilityTheory
