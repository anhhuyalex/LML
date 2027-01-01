/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# The chain rule for the relative entropy of trajectories

The law of a process with transition kernels that depend on the whole past is a composition of
kernels, Mathlib's `ProbabilityTheory.Kernel.partialTraj`. This file has the chain rule for the
relative entropy of two such laws. For Markov chains see `TauCeti.Probability.klDiv_chainPath`.

## Main results

* `InformationTheory.klDiv_partialTraj_comp`: the chain rule on arbitrary measurable spaces.
* `InformationTheory.klDiv_partialTraj_comp_eq_add_sum_lintegral`: the chain rule with the mean of
  the relative entropy of the transitions.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 4.4.
-/

public section

open Finset MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace InformationTheory

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  {κ η : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))}

/-- The law of a trajectory up to the time `b + 1` is the image of the law up to the time `b`,
extended by one step of the kernel `κ b`. -/
theorem partialTraj_succ_comp_measure (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    [∀ n, IsSFiniteKernel (κ n)] {a b : ℕ} (hab : a ≤ b)
    (μ : Measure (Π i : Iic a, X i)) [SFinite μ] :
    Kernel.partialTraj κ a (b + 1) ∘ₘ μ = ((Kernel.partialTraj κ a b ∘ₘ μ) ⊗ₘ κ b).map
      (((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piSingleton b)).trans
        (MeasurableEquiv.IicProdIoc b.le_succ)) := by
  have hκ : Kernel.partialTraj κ b (b + 1) = (Kernel.id ×ₖ κ b).map
      (((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piSingleton b)).trans
        (MeasurableEquiv.IicProdIoc b.le_succ)) := by
    have h := Kernel.map_prod_map (Kernel.id : Kernel (Π i : Iic b, X i) _) (κ b) measurable_id
      (MeasurableEquiv.piSingleton b).measurable
    rw [Kernel.map_id] at h
    rw [Kernel.partialTraj_succ_self, h, ← Kernel.map_comp_right _ (by fun_prop)
      measurable_IicProdIoc]
    rfl
  rw [Kernel.partialTraj_succ_eq_comp hab, ← Measure.comp_assoc, hκ, Measure.compProd_eq_comp_prod]
  exact (Measure.map_comp _ _ (MeasurableEquiv.measurable _)).symm

/-- **Chain rule for the relative entropy of trajectories.** Let two processes have the laws `μ` and
`ν` up to the time `a` and the transition kernels `κ n` and `η n`, which may depend on the whole
past. The relative entropy of their laws up to the time `b` is that of `μ` and `ν` plus, for each
step, the relative entropy of the two transitions from the same past, with the law of the first
process. -/
theorem klDiv_partialTraj_comp [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)] {a b : ℕ}
    (hab : a ≤ b) (μ ν : Measure (Π i : Iic a, X i)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    klDiv (Kernel.partialTraj κ a b ∘ₘ μ) (Kernel.partialTraj η a b ∘ₘ ν) =
      klDiv μ ν + ∑ i ∈ Ico a b, klDiv ((Kernel.partialTraj κ a i ∘ₘ μ) ⊗ₘ κ i)
        ((Kernel.partialTraj κ a i ∘ₘ μ) ⊗ₘ η i) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [partialTraj_succ_comp_measure κ hab, partialTraj_succ_comp_measure η hab,
      Measure.klDiv_map_measurableEquiv, klDiv_compProd_eq_add]
    rw [ih, sum_Ico_succ_top hab, add_assoc]

/-- **Chain rule for the relative entropy of trajectories**, with the mean of the relative entropy
of the transitions in each step. -/
theorem klDiv_partialTraj_comp_eq_add_sum_lintegral [∀ n, IsMarkovKernel (κ n)]
    [∀ n, IsMarkovKernel (η n)]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (Π i : Iic n, X i) (X (n + 1))] {a b : ℕ}
    (hab : a ≤ b) (μ ν : Measure (Π i : Iic a, X i)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (Kernel.partialTraj κ a b ∘ₘ μ) (Kernel.partialTraj η a b ∘ₘ ν) =
      klDiv μ ν + ∑ i ∈ Ico a b, ∫⁻ x, klDiv (κ i x) (η i x) ∂(Kernel.partialTraj κ a i ∘ₘ μ) := by
  simp only [klDiv_partialTraj_comp hab, TauCeti.klDiv_compProd_right]

end InformationTheory
