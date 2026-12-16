/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Independence.Basic
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.Optimization.NTK.Deep.Architecture

/-!
# Splitting One Weight Layer from the Rest of the Initialization

The deep NTK parameters are read from the product space
`(Fin d → ℕ → ℕ → ℝ) × (ℕ → ℝ)` (the first `d` infinite weight populations and the
readout) with the product of standard Gaussians. To condition on
everything except
one layer `i₀`, we use

* the split `ω ↦ (Function.update ω.1 i₀ 0, ω.2)` zeroes the `i₀`-th population of `ω`,
* `fun j i ↦ L j.val i.val`: the top-left `n × n` block of a population, i.e. the weight matrix
  actually used by a width-`n` network.

`measurePreserving_layerSplit` states that `(ω ↦ zeroed ω, fun j i ↦ (ω.1 i₀) j.val i.val)` is a
measure preserving map onto the product of the law of the rest with
`𝒩(0,1)^{n×n}`: the layer is independent of the rest and its block is a standard Gaussian
matrix. This is the interface between the concrete network and the conditional Chebyshev bounds
of `Initialization/GaussianConditioning.lean`.
-/

@[expose]
public section

open MeasureTheory ProbabilityTheory

namespace NTK

/-- Finite-width network parameters read from the weight-population/readout product. -/
noncomputable def deepParams (d n0 n : ℕ) (ω : (Fin d → ℕ → ℕ → ℝ) × (ℕ → ℝ)) :
    DeepMLPParams d n0 n :=
  DeepMLPParams.ofTensor d n0 n (fun k => if h : k < d then ω.1 ⟨k, h⟩ else 0) ω.2

/-- The top-left `n × n` block restriction is measurable. -/
lemma measurable_layerBlock (n : ℕ) :
    Measurable (fun (L : ℕ → ℕ → ℝ) (j : Fin n) (i : Fin n) => L j.val i.val) :=
  measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i =>
    (measurable_pi_apply i.val).comp (measurable_pi_apply j.val)

/-- Replacing the `i₀`-th weight population by `0` is measurable. -/
lemma measurable_zeroLayer {d : ℕ} (i₀ : Fin d) :
    Measurable (fun ω : (Fin d → ℕ → ℕ → ℝ) × (ℕ → ℝ) =>
      (Function.update ω.1 i₀ 0, ω.2)) := by
  refine Measurable.prodMk ?_ measurable_snd
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = i₀
  · subst h; simp only [Function.update_self]; exact measurable_const
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply i).comp measurable_fst

/-- The `n × n` block of a standard Gaussian population is a standard Gaussian matrix. -/
theorem map_layerBlock_infinitePi (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map
      (fun (L : ℕ → ℕ → ℝ) (j : Fin n) (i : Fin n) => L j.val i.val) =
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n =>
          gaussianReal 0 1) := by
  let cols : (ℕ → ℕ → ℝ) → (ℕ → Fin n → ℝ) := fun L j i => L j i.val
  let rows : (ℕ → Fin n → ℝ) → (Fin n → Fin n → ℝ) := fun R j => R j.val
  have hcols : Measurable cols :=
    measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i =>
      (measurable_pi_apply i.val).comp (measurable_pi_apply j)
  have hrows : Measurable rows :=
    measurable_pi_iff.2 fun j => measurable_pi_apply j.val
  have hA : (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ =>
        gaussianReal 0 1).map cols =
      Measure.infinitePi fun _ : ℕ => (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
    map_prefixMap_infinitePi (gaussianReal 0 1) n
  have hB : (Measure.infinitePi fun _ : ℕ => (Measure.pi fun _ : Fin n =>
      gaussianReal 0 1)).map rows =
      Measure.pi fun _ : Fin n => (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
    (Measure.measurePreserving_prefixMap (Measure.pi fun _ : Fin n => gaussianReal 0 1) n).map_eq
  have hcomp : (fun (L : ℕ → ℕ → ℝ) (j : Fin n) (i : Fin n) => L j.val i.val) =
      rows ∘ cols := rfl
  rw [hcomp, ← Measure.map_map hrows hcols, hA, hB]

/-- Under the product Gaussian measure, one layer is independent of the other layers and the
readout. -/
theorem indepFun_layer_zeroLayer {d : ℕ} (i₀ : Fin d) :
    IndepFun (fun ω : (Fin d → ℕ → ℕ → ℝ) × (ℕ → ℝ) => ω.1 i₀)
      (fun ω : (Fin d → ℕ → ℕ → ℝ) × (ℕ → ℝ) => (Function.update ω.1 i₀ 0, ω.2))
      ((Measure.pi fun _ : Fin d =>
          Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).prod
              (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)) :=
  ((iIndepFun_pi fun _ => aemeasurable_id).indepFun_update (fun i => measurable_pi_apply i)
    i₀ 0).fst_prod (measurable_pi_apply i₀)
    ((measurable_zeroLayer i₀).fst.comp (measurable_id.prodMk (measurable_const (a := 0))))

/-- **Layer splitting.** `ω ↦ ((Function.update ω.1 i₀ 0, ω.2), fun j i ↦ (ω.1 i₀) j.val i.val)`
is measure preserving from the initialization law to the product of the law of
`ω ↦ (Function.update ω.1 i₀ 0, ω.2)` with `𝒩(0,1)^{n×n}`. -/
theorem measurePreserving_layerSplit {d : ℕ} (i₀ : Fin d) (n : ℕ) :
    MeasurePreserving
      (fun ω : (Fin d → ℕ → ℕ → ℝ) × (ℕ → ℝ) =>
        ((Function.update ω.1 i₀ 0, ω.2), fun j i => (ω.1 i₀) j.val i.val))
      ((Measure.pi fun _ : Fin d => Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ =>
          gaussianReal 0 1).prod (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
      ((((Measure.pi fun _ : Fin d => Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ
          => gaussianReal 0 1).prod (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)).map
              (fun ω : (Fin d → ℕ → ℕ → ℝ) × (ℕ → ℝ) =>
                (Function.update ω.1 i₀ 0, ω.2))).prod
        (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  have hev : Measurable fun ω : (Fin d → ℕ → ℕ → ℝ) × (ℕ → ℝ) =>
      fun (j : Fin n) (i : Fin n) => (ω.1 i₀) j.val i.val :=
    (measurable_layerBlock n).comp ((measurable_pi_apply i₀).comp measurable_fst)
  have hlaw : ((Measure.pi fun _ : Fin d => Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _
      : ℕ => gaussianReal 0 1).prod (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)).map
          (fun ω : (Fin d → ℕ → ℕ → ℝ) × (ℕ → ℝ) =>
            fun (j : Fin n) (i : Fin n) => (ω.1 i₀) j.val i.val) =
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    have h1 : (fun ω : (Fin d → ℕ → ℕ → ℝ) × (ℕ → ℝ) =>
        fun (j : Fin n) (i : Fin n) => (ω.1 i₀) j.val i.val) =
        ((fun (L : ℕ → ℕ → ℝ) (j : Fin n) (i : Fin n) => L j.val i.val) ∘
          fun w : Fin d → ℕ → ℕ → ℝ => w i₀) ∘ Prod.fst := rfl
    rw [h1, ← Measure.map_map ((measurable_layerBlock n).comp (measurable_pi_apply i₀))
      measurable_fst]
    rw [Measure.map_fst_prod]
    simp only [measure_univ, one_smul]
    have := (measurePreserving_eval (fun _ : Fin d => Measure.infinitePi fun _ : ℕ =>
        Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) i₀).map_eq
    calc Measure.map ((fun (L : ℕ → ℕ → ℝ) (j : Fin n) (i : Fin n) => L j.val i.val) ∘
        fun w : Fin d → ℕ → ℕ → ℝ => w i₀)
          (Measure.pi fun _ : Fin d => Measure.infinitePi fun _ : ℕ =>
            Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
        = Measure.map (fun (L : ℕ → ℕ → ℝ) (j : Fin n) (i : Fin n) => L j.val i.val)
          (Measure.map (fun w : Fin d → ℕ → ℕ → ℝ => w i₀)
          (Measure.pi fun _ : Fin d => Measure.infinitePi fun _ : ℕ =>
            Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)) :=
          (Measure.map_map (measurable_layerBlock n) (measurable_pi_apply i₀)).symm
      _ = (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n =>
          gaussianReal 0 1) := by rw [this]; exact map_layerBlock_infinitePi n
  have hind := (indepFun_layer_zeroLayer i₀).symm.comp measurable_id (measurable_layerBlock n)
  refine ⟨(measurable_zeroLayer i₀).prodMk hev, ?_⟩
  rw [← hlaw]
  exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_zeroLayer i₀).aemeasurable
    hev.aemeasurable).1 (by simpa [Function.comp_def] using hind)

end NTK

end
