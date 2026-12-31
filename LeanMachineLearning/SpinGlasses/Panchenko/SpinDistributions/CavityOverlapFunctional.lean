/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.TiltedReplicaAverage
import LeanMachineLearning.ForMathlib.Probability.Gibbs.AnnealedReplicaSymmetry
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.CavityCoordinates
import TauCeti.Probability.Distributions.Gaussian.Affine
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentFieldCombination
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure

/-!
# The law of the cavity coordinates as a function of the law of the overlaps

The energy of the system with `n` cavity coordinates `ε` has the additional term
`∑ k, ε k * z k a`, where the fields `z k` with the covariance `ξ'(R)` are independent of the Gibbs
measure of the system. Hence the mean averages of functions of the cavity coordinates depend on the
Gibbs measure only through the law of the overlaps of replicas, and they are continuous in this law.

## Main results

* `SpinGlasses.perturbedMean_eq_integral_bind_infinitePi`: mean averages are averages under the
  annealed law of a sequence of replicas.
* `SpinGlasses.cavityMean_eq_integral_tilted`: the cavity coordinates as a Gaussian tilt of the
  Gibbs measure.
* `SpinGlasses.exists_continuousMap_cavityMean_eq`: the continuous function of the law of the
  overlaps.

## Notation

In the namespace `SpinGlasses.CavityPerturbation`:
* `perturbedDisorder[P, A, B; c]` is the law of the disorder of a system with the regularizing
  perturbation;
* `perturbedGibbs[H; ω]` is the Gibbs measure of this system;
* `overlapLaw[P, H, A, B; c; q]` is the law of the array of the overlaps `q` of replicas.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 4.2, proof of
  Theorem 4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set Real
open scoped NNReal Matrix

universe u v

namespace SpinGlasses

open scoped CavityPerturbation

/-- The law of the disorder of a system with the regularizing perturbation: two independent Poisson
variables with the mean `c`, the disorder of the energy, and the copies of the two fields. -/
scoped[CavityPerturbation] notation "perturbedDisorder[" P ", " A ", " B "; " c "]" =>
  Measure.prod (Measure.prod (poissonMeasure c) (poissonMeasure c)) (Measure.prod P copies(A, B))

/-- The Gibbs measure of the energy `H` with the regularizing perturbation, as a function of the
disorder `ω`. -/
scoped[CavityPerturbation] notation "perturbedGibbs[" H "; " ω "]" =>
  Measure.count.tilted fun a => H (Prod.fst (Prod.snd ω)) a +
    regularizing(Prod.fst (Prod.fst ω), Prod.snd (Prod.fst ω), Prod.snd (Prod.snd ω); a)

variable {α R Ω₀ : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Fintype R] [MeasurableSpace Ω₀] {P : Measure Ω₀}
  {H : Ω₀ → α → ℝ} {A B : Matrix α α ℝ}

omit [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The energy with the regularizing perturbation is a measurable function of the disorder. -/
theorem measurable_add_regularizing (hH : ∀ a, Measurable fun ω => H ω a) (a : α) :
    Measurable fun ω : (ℕ × ℕ) × Ω₀ × (ℕ → EuclideanSpace ℝ α) × (ℕ → EuclideanSpace ℝ α) =>
      H ω.2.1 a + regularizing(ω.1.1, ω.1.2, ω.2.2; a) := by
  refine measurable_from_prod_countable_right fun p => ?_
  have h1 (k : Fin p.1) : Measurable fun ω : Ω₀ × (ℕ → EuclideanSpace ℝ α) ×
      (ℕ → EuclideanSpace ℝ α) => log (cosh (ω.2.1 k a)) := by fun_prop
  have h2 (k : Fin p.2) : Measurable fun ω : Ω₀ × (ℕ → EuclideanSpace ℝ α) ×
      (ℕ → EuclideanSpace ℝ α) => ω.2.2 k a := by fun_prop
  have h3 := Finset.measurable_fun_sum Finset.univ fun k _ => h1 k
  have h4 := Finset.measurable_fun_sum Finset.univ fun k _ => h2 k
  have h0 := hH a
  exact (h0.comp measurable_fst).add (h3.add h4 :)

/-- The energy with the regularizing perturbation is an almost everywhere measurable function of the
disorder, if the energy `H` is. -/
theorem aemeasurable_add_regularizing {α Ω₀ : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} {H : Ω₀ → α → ℝ} (hH : AEMeasurable H P)
    (A B : Matrix α α ℝ) (c : ℝ≥0) :
    AEMeasurable (fun (ω : (ℕ × ℕ) × Ω₀ × (ℕ → EuclideanSpace ℝ α) × (ℕ → EuclideanSpace ℝ α)) a =>
      H ω.2.1 a + regularizing(ω.1.1, ω.1.2, ω.2.2; a)) perturbedDisorder[P, A, B; c] :=
  (measurable_pi_iff.2 fun a => measurable_add_regularizing (H := fun (h : α → ℝ) => h)
    measurable_pi_apply a).comp_aemeasurable
      (f := fun ω : (ℕ × ℕ) × Ω₀ × (ℕ → EuclideanSpace ℝ α) × (ℕ → EuclideanSpace ℝ α) =>
        (ω.1, H ω.2.1, ω.2.2))
      (measurable_fst.aemeasurable.prodMk (hH.comp_fst.comp_snd.prodMk (by fun_prop)))

/-- The mean average of a function of finitely many replicas is its average under the annealed law
of a sequence of replicas. -/
theorem perturbedMean_eq_integral_bind_infinitePi {α Ω₀ R : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype R] [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {H : Ω₀ → α → ℝ} (hH : AEMeasurable H P)
    (A B : Matrix α α ℝ) (c : ℝ≥0) {ι : Type*} {e : R → ι} (he : Injective e)
    (Φ : (R → α) → ℝ) :
    perturbedMean[P, H, A, B; c; Φ] = ∫ σ, Φ (fun r => σ (e r))
      ∂(perturbedDisorder[P, A, B; c].bind fun ω =>
        Measure.infinitePi fun _ : ι => perturbedGibbs[H; ω]) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun σ => ‖Φ σ‖
  have hE := aemeasurable_add_regularizing hH A B c
  have hm := (measurable_integral_pi_count_tilted (R := R) (α := α) measurable_pi_apply
    (Θ := fun _ => Φ) fun _ => measurable_const).comp_aemeasurable hE
  rw [Measure.integral_bind_infinitePi_count_tilted_comp hE he]
  exact (integral_prod _ (.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun ω => by
      have hp : IsProbabilityMeasure ((Measure.count : Measure α).tilted fun a =>
        H ω.2.1 a + regularizing(ω.1.1, ω.1.2, ω.2.2; a)) := isProbabilityMeasure_tilted .of_finite
      exact abs_integral_le_of_forall_abs_le _ hC))).symm

omit [Nonempty α] [MeasurableSingletonClass α] in
/-- The mean average with cavity coordinates does not change if the energy changes on a null set of
the disorder. -/
theorem cavityMean_congr_ae {H' : Ω₀ → α → ℝ} (h : H =ᵐ[P] H') (A B : Matrix α α ℝ)
    (n : ℕ) (c : ℝ≥0) (Φ : (R → α × (Fin n → ℤˣ)) → ℝ) :
    cavityMean[P, H, A, B; n, c; Φ] = cavityMean[P, H', A, B; n, c; Φ] :=
  integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae
    (((Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst).ae h).mono
      fun ω hω => by simp only [comp_apply] at hω; simp only [hω]))

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Independent copies of a Gaussian vector on `α`, extended to `α × S` by functions that do not
depend on the second coordinate. -/
private lemma infinitePi_multivariateGaussian_submatrix_fst {S : Type*} [Fintype S] [DecidableEq S]
    {D : Matrix α α ℝ} (hD : D.PosSemidef) :
    Measure.infinitePi (fun _ : ℕ => multivariateGaussian 0
      (D.submatrix (Prod.fst : α × S → α) Prod.fst)) =
        (Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 D).map
          fun w k => WithLp.toLp 2 fun x : α × S => w k x.1 := by
  have h := Measure.infinitePi_map_pi (fun _ : ℕ => multivariateGaussian 0 D)
    (f := fun _ z => WithLp.toLp 2 fun x : α × S => z x.1) fun _ => by fun_prop
  simp only [TauCeti.Probability.map_comp_multivariateGaussian 0 hD, PiLp.zero_apply,
    show (WithLp.toLp 2 fun _ : α × S => (0 : ℝ)) = 0 from rfl] at h
  exact h.symm

/-- **The cavity coordinates as a Gaussian tilt of the Gibbs measure.** Attach `n` independent
signs `ε` to the configurations of the system. The system with `n` cavity coordinates is the Gibbs
measure of the system, tilted by the energy `∑ k, ε k * z k`, where the copies `z k` of the field
are independent of the disorder of the system. -/
theorem cavityMean_eq_integral_tilted [IsProbabilityMeasure P]
    (hH : AEMeasurable H P) (hA : A.PosSemidef) (hB : B.PosSemidef) (n : ℕ) (c : ℝ≥0)
    (Φ : (R → α × (Fin n → ℤˣ)) → ℝ) :
    cavityMean[P, H, A, B; n, c; Φ] =
      ∫ ω : (ℕ × ℕ) × Ω₀ × (ℕ → EuclideanSpace ℝ α) × (ℕ → EuclideanSpace ℝ α),
        ∫ z : ℕ → EuclideanSpace ℝ α, ∫ σ, Φ σ ∂(Measure.pi fun _ =>
          ((perturbedGibbs[H; ω]).prod (uniformOn (univ : Set (Fin n → ℤˣ)))).tilted
            fun x => ∑ k : Fin n, ((x.2 k : ℤ) : ℝ) * z k x.1)
        ∂(Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 A)
      ∂perturbedDisorder[P, A, B; c] := by
  wlog hHm : Measurable H generalizing H
  · rw [cavityMean_congr_ae hH.ae_eq_mk, this hH.measurable_mk.aemeasurable hH.measurable_mk]
    refine integral_congr_ae (((Measure.quasiMeasurePreserving_fst.comp
      Measure.quasiMeasurePreserving_snd).ae hH.ae_eq_mk).mono fun ω hω => ?_)
    simp only [comp_apply] at hω
    simp only [hω]
  replace hH := measurable_pi_iff.1 hHm
  obtain ⟨M, hM⟩ := Finite.exists_le fun σ => |Φ σ|
  let Z := Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 A
  let F : (((ℕ × ℕ) × Ω₀ × (ℕ → EuclideanSpace ℝ α) × (ℕ → EuclideanSpace ℝ α)) ×
      (ℕ → EuclideanSpace ℝ α)) → ℝ := fun q => ∫ σ, Φ σ ∂(Measure.pi fun _ =>
    Measure.count.tilted fun x : α × (Fin n → ℤˣ) => (H q.1.2.1 x.1 +
      regularizing(q.1.1.1, q.1.1.2, q.1.2.2; x.1)) + ∑ k : Fin n, ((x.2 k : ℤ) : ℝ) * q.2 k x.1)
  have hF : Measurable F := by
    refine measurable_integral_pi_count_tilted (fun x => ?_) fun σ => measurable_const
    refine ((measurable_add_regularizing hH x.1).comp measurable_fst).add
      (Finset.measurable_sum _ fun k _ => ?_)
    fun_prop
  have hFb : ∀ q, ‖F q‖ ≤ M := fun q => abs_integral_le_of_forall_abs_le _ hM
  simp only [count_tilted_prod_uniformOn_tilted]
  have hFi : Integrable F (perturbedDisorder[P, A, B; c].prod Z) :=
    .of_bound hF.aestronglyMeasurable M (ae_of_all _ hFb)
  refine Eq.trans ?_ (integral_prod (fun ω => ∫ z, F (ω, z) ∂Z) hFi.integral_prod_left).symm
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  let e : (ℕ → EuclideanSpace ℝ α) → ℕ → EuclideanSpace ℝ (α × (Fin n → ℤˣ)) :=
    fun w k => WithLp.toLp 2 fun x => w k x.1
  have hem : Measurable e := by fun_prop
  have hT : (P.prod Z).prod copies(A.submatrix Prod.fst Prod.fst, B.submatrix Prod.fst Prod.fst) =
      ((P.prod Z).prod copies(A, B)).map (Prod.map id (Prod.map e e)) := by
    have he {D : Matrix α α ℝ} (hD : D.PosSemidef) : MeasurePreserving e
        (Measure.infinitePi fun _ => multivariateGaussian 0 D)
        (Measure.infinitePi fun _ => multivariateGaussian 0 (D.submatrix Prod.fst Prod.fst)) :=
      ⟨hem, (infinitePi_multivariateGaussian_submatrix_fst hD).symm⟩
    exact ((MeasurePreserving.id (P.prod Z)).prod ((he hA).prod (he hB))).map_eq.symm
  have hm : Measurable fun q : (Ω₀ × (ℕ → EuclideanSpace ℝ α)) ×
      (ℕ → EuclideanSpace ℝ α) × (ℕ → EuclideanSpace ℝ α) => F ((p, q.1.1, q.2), q.1.2) :=
    hF.comp (by fun_prop)
  rw [hT]
  refine (integral_map (by fun_prop) ?_).trans ((integral_congr_ae (ae_of_all _ fun q => ?_)).trans
    (Integrable.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun q => hFb _)).integral_prod_prod_right_comm)
  · have h (x : α × (Fin n → ℤˣ)) : Measurable fun w : Ω₀ × (ℕ → EuclideanSpace ℝ α) =>
        H w.1 x.1 + ∑ k : Fin n, ((x.2 k : ℤ) : ℝ) * w.2 k x.1 :=
      ((hH x.1).comp measurable_fst).add (Finset.measurable_sum _ fun k _ => by fun_prop)
    refine (measurable_integral_pi_count_tilted (R := R) (α := α × (Fin n → ℤˣ)) (Θ := fun _ => Φ)
      (fun x => ?_) fun σ => measurable_const).aestronglyMeasurable
    exact (measurable_add_regularizing h x).comp (measurable_prodMk_left (x := p))
  · exact congrArg (fun g => ∫ σ, Φ σ ∂(Measure.pi fun _ => Measure.count.tilted g))
      (funext fun x => add_right_comm _ _ _)

/-- The law of the array of overlaps `q (σ l) (σ l')` of replicas `σ` from the Gibbs measure of the
energy `H` with the regularizing perturbation, averaged over the disorder. -/
scoped[CavityPerturbation] notation "overlapLaw[" P ", " H ", " A ", " B "; " c "; " q "]" =>
  Measure.map (fun σ l l' => q (σ l) (σ l')) (Measure.bind perturbedDisorder[P, A, B; c] fun ω =>
    Measure.infinitePi fun _ : ℕ => perturbedGibbs[H; ω])

omit [Fintype R] [Nonempty α] [MeasurableSingletonClass α] in
/-- The law of the overlaps does not change if the energy changes on a null set of the disorder. -/
theorem overlapLaw_congr_ae {H' : Ω₀ → α → ℝ} (h : H =ᵐ[P] H') (A B : Matrix α α ℝ)
    (c : ℝ≥0) (q : α → α → ℝ) : overlapLaw[P, H, A, B; c; q] = overlapLaw[P, H', A, B; c; q] :=
  congrArg (Measure.map _) (Measure.bind_congr_right (((Measure.quasiMeasurePreserving_fst.comp
    Measure.quasiMeasurePreserving_snd).ae h).mono fun ω hω => by
      simp only [comp_apply] at hω; simp only [hω]))

/-- The law of the overlaps is a probability measure. -/
theorem isProbabilityMeasure_overlapLaw {α Ω₀ : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {H : Ω₀ → α → ℝ} (hH : AEMeasurable H P)
    (A B : Matrix α α ℝ) (c : ℝ≥0) (q : α → α → ℝ) :
    IsProbabilityMeasure overlapLaw[P, H, A, B; c; q] := by
  rw [overlapLaw_congr_ae hH.ae_eq_mk]
  exact isProbabilityMeasure_of_eq_map_bind (measurable_count_tilted _ fun a =>
    measurable_add_regularizing (measurable_pi_iff.1 hH.measurable_mk) a) rfl

/-- **The law of the cavity coordinates is a continuous function of the law of the overlaps.** Let
`G` be a random probability measure on a space `S` with an overlap `q` in `[-1, 1]`. Attach `n`
independent signs `ε` to the points of `S`, and tilt by a centered Gaussian energy with the
covariance `(∑ k, ε k ε' k) f (q s s')`, where `f` is continuous on `[-1, 1]`. The mean average of a
function `Ψ` of the signs of finitely many replicas is the value of a continuous function `Φ` at the
law of the overlap array of `G`.

In particular, this holds for the cavity coordinates of a finite system with the regularizing
perturbation. The function `Φ` depends only on `f`, `n` and `Ψ`, so it is the same for a finite
system and for the limits of these systems. -/
theorem exists_continuousMap_cavityMean_eq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) (n : ℕ)
    (Ψ : (R → Fin n → ℤˣ) → ℝ) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ),
      (∀ (S : Type u) [MeasurableSpace S] (q : S → S → ℝ), Measurable (uncurry q) →
        (∀ s s', q s s' ∈ Icc (-1 : ℝ) 1) →
        ∀ (A : Type max u v) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (g : S × (Fin n → ℤˣ) → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ x, ∫ ω, g x ω ∂P = 0) →
        (∀ x y, ∫ ω, g x ω * g y ω ∂P =
          (∑ k, ((x.2 k : ℤ) : ℝ) * ((y.2 k : ℤ) : ℝ)) * f (q x.1 y.1)) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Φ Λ = ∫ a, ∫ ω, ∫ τ : R → S × (Fin n → ℤˣ), Ψ (fun r => (τ r).2) ∂(Measure.pi fun _ =>
            ((G a).prod (uniformOn univ)).tilted fun x => g x ω) ∂P ∂μ) ∧
      ∀ (α : Type u) [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
        [MeasurableSingletonClass α] (q : α → α → ℝ), (∀ a b, q a b ∈ Icc (-1 : ℝ) 1) →
        ∀ A B : Matrix α α ℝ, A.PosSemidef → B.PosSemidef → (∀ a b, A a b = f (q a b)) →
        ∀ (Ω₀ : Type v) [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
          (H : Ω₀ → α → ℝ), AEMeasurable H P → ∀ (c : ℝ≥0)
          (Λ : ProbabilityMeasure (ℕ → ℕ → ℝ)),
        (Λ : Measure (ℕ → ℕ → ℝ)) = overlapLaw[P, H, A, B; c; q] →
        Φ Λ = cavityMean[P, H, A, B; n, c;
          fun σ : R → α × (Fin n → ℤˣ) => Ψ fun r => (σ r).2] := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨b, hb⟩ := Finite.exists_le fun e => |Ψ e|
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  let C : ℝ → (Fin n → ℤˣ) → (Fin n → ℤˣ) → ℝ := fun x e e' =>
    (∑ k, ((e k : ℤ) : ℝ) * ((e' k : ℤ) : ℝ)) * IccExtend h1 ((Icc (-1 : ℝ) 1).domRestrict f) x
  have hC : Continuous fun p : ℝ × (Fin n → ℤˣ) × (Fin n → ℤˣ) => C p.1 p.2.1 p.2.2 := by
    have h2 : Continuous (IccExtend h1 ((Icc (-1 : ℝ) 1).domRestrict f)) :=
      hf.domRestrict.Icc_extend'
    have h3 : Continuous fun p : (Fin n → ℤˣ) × (Fin n → ℤˣ) =>
        ∑ k, ((p.1 k : ℤ) : ℝ) * ((p.2 k : ℤ) : ℝ) := continuous_of_discreteTopology
    exact (h3.comp continuous_snd).mul (h2.comp continuous_fst)
  obtain ⟨Φ, hΦ⟩ := exists_continuousMap_integral_pi_tilted.{u, u, max u v}
    (ν := uniformOn (univ : Set (Fin n → ℤˣ))) hC (n * M.toNNReal) (F := Ψ) (.of_discrete) hb
  have hsum := fun S [MeasurableSpace S] (q : S → S → ℝ) hqm
      (hq : ∀ s s', q s s' ∈ Icc (-1 : ℝ) 1) A [MeasurableSpace A] μ [IsProbabilityMeasure μ] G
      [∀ a, IsProbabilityMeasure (G a)] hG Ω [MeasurableSpace Ω] P g hgm hg h0
      (hc : ∀ x y, ∫ ω, g x ω * g y ω ∂P =
        (∑ k, ((x.2 k : ℤ) : ℝ) * ((y.2 k : ℤ) : ℝ)) * f (q x.1 y.1)) =>
    hΦ S q hqm A μ G hG Ω P g hgm hg h0 (fun x => by
      rw [NNReal.coe_mul, NNReal.coe_natCast]
      simp only [sq, hc]
      exact (le_abs_self _).trans (abs_mul_le_mul_of_abs_le
        ((Int.abs_sum_units_mul_units_le _ _).trans_eq (by simp))
        ((hM _ (hq _ _)).trans (le_coe_toNNReal M))))
      fun x y => by
        rw [hc]
        simp only [C, IccExtend_of_mem h1 _ (hq x.1 y.1), domRestrict_apply]
  refine ⟨Φ, hsum, fun α _ _ _ _ _ q hq A B hA hB hAq Ω₀ _ P _ H hH c Λ hΛ => ?_⟩
  obtain ⟨H', hH', e⟩ := hH
  rw [overlapLaw_congr_ae e] at hΛ
  rw [cavityMean_congr_ae e]
  have hz := hasGaussianLaw_sum_mul_infinitePi_of_centered (ι := ℕ) (κ := Fin n)
    (X := fun (x : EuclideanSpace ℝ α) a => x a) (by fun_prop)
    (hasGaussianLaw_ofLp_multivariateGaussian A)
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 A)
    Fin.val_injective (fun (x : α × (Fin n → ℤˣ)) k => ((x.2 k : ℤ) : ℝ)) Prod.fst
  simp only [integral_mul_eval_multivariateGaussian hA, hAq] at hz
  have hG : Measurable fun ω : (ℕ × ℕ) × Ω₀ × (ℕ → EuclideanSpace ℝ α) ×
      (ℕ → EuclideanSpace ℝ α) => perturbedGibbs[H'; ω] :=
    measurable_count_tilted _ fun a => measurable_add_regularizing (measurable_pi_iff.1 hH') a
  rw [hsum α q .of_discrete hq _ perturbedDisorder[P, A, B; c] _ hG (ℕ → EuclideanSpace ℝ α)
    (Measure.infinitePi fun _ => multivariateGaussian 0 A)
    (fun x z => ∑ k : Fin n, ((x.2 k : ℤ) : ℝ) * z k x.1) ?_ hz.1.isGaussianProcess hz.2.1
    hz.2.2 Λ hΛ, cavityMean_eq_integral_tilted hH'.aemeasurable hA hB n c]
  refine measurable_from_prod_countable_right fun x => Finset.measurable_sum _ fun k _ => ?_
  have : Measurable fun z : ℕ → EuclideanSpace ℝ α => ((x.2 k : ℤ) : ℝ) * z k x.1 := by fun_prop
  exact this

end SpinGlasses
