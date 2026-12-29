/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiRestrictSubtype
import LeanMachineLearning.Optimization.Renormalization.RGFlow.DepthInduction
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import LeanMachineLearning.Optimization.Renormalization.RGFlow.FourPointVertex
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# Marginalization rules

This file formalizes `docs/Renormalization.md`'s `eq:marginalization-rule`/`eq:sum-rule-mlp`: the
statistics of finitely many samples and neurons of a layer depend on the rest of the layer only
through a restriction, not a re-derivation. The metric-level half of this fact is definitional
(`NeuralNetwork.layerCovariance`'s defining sum ranges over the *neuron* index `ι`, not the sample
index `A`, so it is already well-defined on any sub-collection of samples without restriction); the
measure-level half — that the *law* of a subsample is the marginal of the full law, not merely a
formula that happens to agree — is `map_restrict_eq_outputLaw_restrict`.

See `LML/blueprint/src/chapters/renormalization.tex`, Chapter "RG flow of preactivations",
Section "Marginalization rules".
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter NeuralNetwork Renormalization
open scoped ENNReal NNReal

namespace RGFlow

universe uA uI

variable {A : Type uA} {ι : Type uI} [Fintype ι] [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
/-- The stochastic metric restricted to two samples in a subset `B` is already computed by the
same formula applied to `B`'s own realization: no restriction operation is needed, since
`layerCovariance`'s sum ranges over neurons, not samples. This is the metric-level content of
`eq:marginalization-rule`, and needs no measure theory. -/
theorem stochasticMetric_eq_of_mem (p : InitHyperparams) (σ : ℝ → ℝ) (z : A → ι → ℝ)
    (B : Finset A) {a₁ a₂ : A} (h₁ : a₁ ∈ B) (h₂ : a₂ ∈ B) :
    stochasticMetric p σ z a₁ a₂ =
      stochasticMetric p σ (fun (b : {a // a ∈ B}) i => z b i) ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ := rfl

/-- **Restriction to a subsample and a subset of neurons.**

Let `B ⊆ A` and `I ⊆ κ` be finite. The pushforward of layer `ℓ`'s marginal law under the
coordinate-restriction map to `I`-indexed neurons and `B`-indexed samples equals the marginal law
of layer `ℓ` computed with the dataset restricted to `B` and the neuron set restricted to `I`.

Proof: the marginal of a product measure on some of its factors is the product of these factors
(`MeasureTheory.Measure.map_pi_restrict_subtype`), and selected coordinates of a centered Gaussian
vector are a centered Gaussian vector whose covariance is the corresponding submatrix
(`TauCeti.Probability.map_comp_multivariateGaussian`).
Source: `eq:marginalization-rule` and `eq:sum-rule-mlp`. -/
theorem map_restrict_eq_outputLaw_restrict
    {κ : Type*} [Fintype κ] (p : InitHyperparams) (σ : ℝ → ℝ) (z : A → ι → ℝ)
    (B : Finset A) (I : Finset κ) :
    Measure.map
      (fun w : κ → EuclideanSpace ℝ A =>
        fun (j : I) => (EuclideanSpace.equiv B ℝ).symm (fun a : B => (w j).ofLp (a : A)))
      (Measure.pi (fun _ : κ => multivariateGaussian 0 (stochasticMetric p σ z))) =
    Measure.pi (fun _ : I =>
      multivariateGaussian 0 (fun a₁ a₂ : B => stochasticMetric p σ z (a₁ : A) (a₂ : A))) := by
  have hB : Measurable fun x : EuclideanSpace ℝ A =>
      (EuclideanSpace.equiv B ℝ).symm fun a : B => x.ofLp (a : A) := by fun_prop
  have hG := TauCeti.Probability.map_comp_multivariateGaussian (0 : EuclideanSpace ℝ A)
    (stochasticMetric_posSemidef p σ z) (Subtype.val : B → A)
  have hI := Measure.pi_map_comp_of_injective
    (fun _ : κ => multivariateGaussian 0 (stochasticMetric p σ z))
    (Subtype.val_injective (p := (· ∈ I)))
  have hr : Measurable fun (v : I → EuclideanSpace ℝ A) (j : I) =>
      (EuclideanSpace.equiv B ℝ).symm fun a : B => (v j).ofLp (a : A) :=
    Measurable.of_eval fun j => hB.comp (measurable_pi_apply j)
  refine (Measure.map_map (f := fun (w : κ → EuclideanSpace ℝ A) (j : I) => w j) hr
    (Measurable.of_eval fun j => measurable_pi_apply _)).symm.trans ?_
  rw [hI, Measure.pi_map_pi fun _ => hB.aemeasurable]
  exact congrArg _ (funext fun _ => hG)

omit [Fintype A] [DecidableEq A] in
/-- **Vertex and kernel recursions need only finitely many samples.**

Immediate corollary of `stochasticMetric_eq_of_mem`: the right-hand sides of
`meanMetric_sub_gaussianExpectation_isBigO` and `fourPointVertex_sub_gaussianExpectation_isBigO`,
evaluated at a fixed finite tuple of samples, depend on the previous layer's metric only through its
restriction to those samples.

The activation is assumed to be measurable. The right-hand side integrates against an image measure,
and the change of variables needs that the entries of the metric are measurable functions of the
batch. The hypothesis is used in the proof, and we do not know whether it is needed.

Source: subsubsection "Marginalization over samples," book lines 3023-3036. -/
theorem fourPointVertex_eq_of_mem (ν : Measure (A → ι → ℝ)) (n : ℕ) (p : InitHyperparams)
    {σ : ℝ → ℝ} (hσ : Measurable σ) (B : Finset A) {a₁ a₂ a₃ a₄ : A}
    (h₁ : a₁ ∈ B) (h₂ : a₂ ∈ B) (h₃ : a₃ ∈ B) (h₄ : a₄ ∈ B) :
    fourPointVertex ν n p σ a₁ a₂ a₃ a₄ =
      (n : ℝ) * jointCumulant (ν.map (fun z (b : {a // a ∈ B}) i => z (b : A) i))
        ![fun z => stochasticMetric p σ z ⟨a₁, h₁⟩ ⟨a₂, h₂⟩,
          fun z => stochasticMetric p σ z ⟨a₃, h₃⟩ ⟨a₄, h₄⟩] := by
  have hr : Measurable fun (z : A → ι → ℝ) (b : {a // a ∈ B}) i => z (b : A) i := by fun_prop
  have hG := measurable_stochasticMetric (A := {a // a ∈ B}) (ι := ι) p hσ
  rw [fourPointVertex, jointCumulant_two, jointCumulant_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h (f : ({a // a ∈ B} → ι → ℝ) → ℝ) (hf : Measurable f) :
      ∫ z, f z ∂ν.map (fun (z : A → ι → ℝ) (b : {a // a ∈ B}) i => z (b : A) i) =
        ∫ z, f fun b i => z (b : A) i ∂ν :=
    integral_map hr.aemeasurable hf.aestronglyMeasurable
  have hmul : Measurable fun z : {a // a ∈ B} → ι → ℝ =>
      stochasticMetric p σ z ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ * stochasticMetric p σ z ⟨a₃, h₃⟩ ⟨a₄, h₄⟩ :=
    hG.eval_matrix.mul hG.eval_matrix
  rw [h _ hmul, h _ hG.eval_matrix, h _ hG.eval_matrix]
  rfl

end RGFlow
