/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Gaussian processes on product spaces

Gaussian processes on different probability spaces become independent, jointly Gaussian processes on
the product space. In particular, a finite family of independent copies of a Gaussian process is
Gaussian. The index sets are arbitrary: no measurability of the paths is needed, because a Gaussian
process is determined by its values at finitely many points at a time. For sums of two independent
processes see `ProbabilityTheory.IsGaussianProcess.add_prod`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.comp_measurePreserving`: the composition of a Gaussian
  process with a measure preserving map.
* `ProbabilityTheory.IsGaussianProcess.pi_eval`: Gaussian processes on the factors of a finite
  product are jointly Gaussian.
* `ProbabilityTheory.variance_sub_eval_pi`: the variance of a difference of functions of two
  different coordinates.
-/

open MeasureTheory

public section

namespace ProbabilityTheory

variable {Ω Ω' T E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {Q : Measure Ω'} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- The composition of a Gaussian process with a measure preserving map is a Gaussian process. -/
theorem IsGaussianProcess.comp_measurePreserving {F : Type*} [MeasurableSpace F]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] {X : T → Ω → F}
    (hX : IsGaussianProcess X P) {f : Ω' → Ω} (hf : MeasurePreserving f Q P) :
    IsGaussianProcess (fun t ω => X t (f ω)) Q where
  hasGaussianLaw I := by
    have h := hX.hasGaussianLaw I
    have hm : AEMeasurable (fun ω => I.restrict (X · ω)) (Q.map f) :=
      hf.map_eq.symm ▸ h.aemeasurable
    refine ⟨AEMeasurable.comp_aemeasurable hm hf.aemeasurable, ?_⟩
    have h1 := AEMeasurable.map_map_of_aemeasurable hm hf.aemeasurable
    rw [hf.map_eq] at h1
    exact h1 ▸ h.isGaussian_map

variable [CompleteSpace E]

/-- **Gaussian processes on the factors of a finite product** are jointly Gaussian on the product.
For equal factors and processes these are independent copies of one process. -/
theorem IsGaussianProcess.pi_eval {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} {X : ∀ i, T → Ω i → E}
    (hX : ∀ i, IsGaussianProcess (X i) (P i)) :
    IsGaussianProcess (fun (q : ι × T) (ω : ∀ i, Ω i) => X q.1 q.2 (ω q.1)) (Measure.pi P) where
  hasGaussianLaw I := by
    classical
    have := fun i => (hX i).isProbabilityMeasure
    let B : Finset T := I.image Prod.snd
    have hB (i : ι) : IsGaussianProcess (fun (t : B) (ω : ∀ i, Ω i) => X i t (ω i))
        (Measure.pi P) :=
      ((hX i).comp_right Subtype.val).comp_measurePreserving (measurePreserving_eval P i)
    have hind : iIndepFun (fun i (ω : ∀ i, Ω i) (t : B) => X i t (ω i)) (Measure.pi P) :=
      iIndepFun_pi (X := fun i ω (t : B) => X i t ω) fun i =>
        AEMeasurable.of_eval fun t => (hX i).aemeasurable t
    exact ((hind.isGaussianProcess_prod hB).comp_right fun q : I =>
      (q.val.1, ⟨q.val.2, Finset.mem_image_of_mem _ q.property⟩)).hasGaussianLaw_pi

/-- The variance of the difference of two functions of different coordinates is the sum of their
variances. -/
theorem variance_sub_eval_pi {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {i j : ι} (hij : i ≠ j) {f : Ω i → ℝ} {h : Ω j → ℝ} (hf : MemLp f 2 (P i))
    (hh : MemLp h 2 (P j)) :
    Var[fun ω => f (ω i) - h (ω j); Measure.pi P] = Var[f; P i] + Var[h; P j] := by
  have hi := measurePreserving_eval P i
  have hj := measurePreserving_eval P j
  have hind : IndepFun (fun ω : ∀ i, Ω i => f (ω i)) (fun ω => -h (ω j)) (Measure.pi P) :=
    IndepFun.comp₀ (φ := f) (ψ := fun x => -h x)
      ((iIndepFun_pi (μ := P) (X := fun _ ω => ω) fun _ => aemeasurable_id).indepFun hij)
      hi.aemeasurable hj.aemeasurable (hi.map_eq.symm ▸ hf.aemeasurable)
      (hj.map_eq.symm ▸ hh.aemeasurable.neg)
  have h1 := hind.variance_add (hf.comp_measurePreserving hi) (hh.comp_measurePreserving hj).neg
  have h2 : Var[fun ω => f (ω i); Measure.pi P] = Var[f; P i] :=
    hi.variance_fun_comp hf.aemeasurable
  have h3 : Var[fun ω => -h (ω j); Measure.pi P] = Var[h; P j] := by
    rw [variance_fun_neg]
    exact hj.variance_fun_comp hh.aemeasurable
  calc _ = Var[fun ω => f (ω i); Measure.pi P] + Var[fun ω => -h (ω j); Measure.pi P] := h1
    _ = _ := by rw [h2, h3]

end ProbabilityTheory

end
