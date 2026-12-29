/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.RadonNikodym
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling

/-!
# Measurable maximal couplings of kernels

Two probability measures have a coupling for which the two coordinates differ with the least
possible probability, half of their distance in total variation
(`TauCeti.exists_isCoupling_measure_ne_eq`).
For two kernels `κ` and `η` this file proves that the maximal couplings of `κ a` and `η a` can be
chosen as a kernel, that is, measurably in `a`. So they can be used at each step of the construction
of a process. By gluing, three kernels have a coupling which is maximal for the first and the second
and for the second and the third.

The common part of `κ a` and `η a` has the density `min f 1` with respect to `η a`, where `f` is the
density of `κ` with respect to `η`. It is put on the diagonal. The excesses are
`(f - 1) • η + κ.singularPart η` and `(1 - f) • η`, which have the same mass. They are coupled
independently of each other.

## Main results

* `ProbabilityTheory.Kernel.exists_isCoupling_measure_ne_eq`: the measurable maximal coupling.
* `ProbabilityTheory.Kernel.exists_isMarkovKernel_isCoupling_isCoupling`: the coupling of three
  kernels.
* `ProbabilityTheory.Kernel.exists_isMarkovKernel_measureReal_ne_le_of_doeblin`: one step of the
  coupling of a Markov chain with an arbitrary process.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.5(a) and (b).
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]

/-- The common part of two kernels has the density `min (dκ/dη) 1` with respect to `η`. This is the
inequality for the total mass. -/
private lemma inf_apply_univ_le_withDensity_min_rnDeriv
    [MeasurableSpace.CountableOrCountablyGenerated A Y] (κ η : Kernel A Y)
    [IsFiniteKernel κ] [IsFiniteKernel η] (a : A) :
    (κ a ⊓ η a) univ ≤ η.withDensity (fun a y ↦ min (κ.rnDeriv η a y) 1) a univ := by
  let f := κ.rnDeriv η
  have hf : Measurable (Function.uncurry f) := measurable_rnDeriv κ η
  have hfa (a) : Measurable (f a) := measurable_rnDeriv_right κ η a
  have hm : Measurable (Function.uncurry fun a y ↦ min (f a y) 1) := hf.min measurable_const
  let m : Kernel A Y := η.withDensity fun a y ↦ min (f a y) 1
  obtain ⟨s, hs, hs1, hs2⟩ := mutuallySingular_singularPart κ η a
  have ht : MeasurableSet {y | f a y ≤ 1} := measurableSet_le (hfa a) measurable_const
  have e1 : (κ a ⊓ η a) (s ∩ {y | f a y ≤ 1}) ≤ m a (s ∩ {y | f a y ≤ 1}) := by
    refine ((inf_le_left : κ a ⊓ η a ≤ κ a) _).trans ?_
    conv_lhs => rw [← rnDeriv_add_singularPart κ η]
    rw [FunLike.coe_add, Pi.add_apply, _root_.add_apply,
      measure_mono_null inter_subset_left hs1, add_zero, Kernel.withDensity_apply' _ hf,
      Kernel.withDensity_apply' _ hm]
    exact (setLIntegral_congr_fun (hs.inter ht) fun y hy ↦ (min_eq_left hy.2).symm).le
  have e2 : (κ a ⊓ η a) {y | f a y ≤ 1}ᶜ ≤ m a {y | f a y ≤ 1}ᶜ := by
    refine ((inf_le_right : κ a ⊓ η a ≤ η a) _).trans ?_
    rw [Kernel.withDensity_apply' _ hm, ← setLIntegral_one]
    exact (setLIntegral_congr_fun ht.compl fun y hy ↦
      (min_eq_right (not_le.1 hy).le).symm).le
  have e3 : (κ a ⊓ η a) sᶜ = 0 :=
    le_antisymm (((inf_le_right : κ a ⊓ η a ≤ η a) _).trans hs2.le) zero_le
  calc (κ a ⊓ η a) univ
      ≤ (κ a ⊓ η a) ({y | f a y ≤ 1} ∪ {y | f a y ≤ 1}ᶜ) := by rw [union_compl_self]
    _ ≤ (κ a ⊓ η a) {y | f a y ≤ 1} + (κ a ⊓ η a) {y | f a y ≤ 1}ᶜ := measure_union_le _ _
    _ ≤ m a {y | f a y ≤ 1} + m a {y | f a y ≤ 1}ᶜ := by
        refine add_le_add ?_ e2
        · rw [← measure_inter_add_sdiff _ hs, inter_comm]
          refine (add_le_add e1 ((measure_mono (sdiff_subset_compl _ _)).trans e3.le)).trans ?_
          rw [add_zero]
          exact measure_mono inter_subset_right
    _ = m a univ := measure_add_measure_compl ht

/-- **The common part of two kernels and the excesses.** Two finite kernels with the same masses
are the sum of a common kernel and of excesses with half of the mass of the total variation
distance. -/
theorem exists_add_eq_add_eq_univ_eq_etvDist_div_two
    [MeasurableSpace.CountableOrCountablyGenerated A Y] (κ η : Kernel A Y)
    [IsFiniteKernel κ] [IsFiniteKernel η] (h : ∀ a, κ a univ = η a univ) :
    ∃ m κ' η' : Kernel A Y, m + κ' = κ ∧ m + η' = η ∧
      ∀ a, κ' a univ = etvDist (κ a) (η a) / 2 ∧ η' a univ = etvDist (κ a) (η a) / 2 := by
  let f := κ.rnDeriv η
  have hf : Measurable (Function.uncurry f) := measurable_rnDeriv κ η
  have hfa (a) : Measurable (f a) := measurable_rnDeriv_right κ η a
  have hm : Measurable (Function.uncurry fun a y ↦ min (f a y) 1) := hf.min measurable_const
  have h1 : Measurable (Function.uncurry fun a y ↦ f a y - 1) := hf.sub_const 1
  have h2 : Measurable (Function.uncurry fun a y ↦ 1 - f a y) := measurable_const.sub hf
  let m : Kernel A Y := η.withDensity fun a y ↦ min (f a y) 1
  have hκ : m + (η.withDensity (fun a y ↦ f a y - 1) + κ.singularPart η) = κ := by
    ext a : 1
    conv_rhs => rw [← rnDeriv_add_singularPart κ η]
    simp only [m, FunLike.coe_add, Pi.add_apply]
    rw [← add_assoc, Kernel.withDensity_apply _ hm, Kernel.withDensity_apply _ h1]
    rw [Kernel.withDensity_apply _ hf]
    rw [← MeasureTheory.withDensity_add_left ((hfa a).min measurable_const)]
    congr 2
    ext y
    rcases le_total (f a y) 1 with hy | hy <;> simp [hy, tsub_eq_zero_of_le]
  have hη : m + η.withDensity (fun a y ↦ 1 - f a y) = η := by
    ext a : 1
    simp only [m, FunLike.coe_add, Pi.add_apply]
    rw [Kernel.withDensity_apply _ hm, Kernel.withDensity_apply _ h2,
      ← MeasureTheory.withDensity_add_left ((hfa a).min measurable_const)]
    conv_rhs => rw [← MeasureTheory.withDensity_one (μ := η a)]
    congr 1
    ext y
    rcases le_total (f a y) 1 with hy | hy <;> simp [hy, tsub_eq_zero_of_le]
  have hinf (a : A) : m a univ = (κ a ⊓ η a) univ := by
    have hle : m a ≤ κ a ⊓ η a := by
      refine le_inf ?_ ?_
      · conv_rhs => rw [← hκ]
        exact Measure.le_add_right le_rfl
      · conv_rhs => rw [← hη]
        exact Measure.le_add_right le_rfl
    refine le_antisymm (hle univ) ?_
    exact inf_apply_univ_le_withDensity_min_rnDeriv κ η a
  have hθ (a : A) : etvDist (κ a) (η a) / 2 = κ a univ - m a univ := by
    rw [etvDist_eq_two_mul_measure_univ_sub_inf (h a), hinf, mul_comm,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  have hfin (a : A) : m a univ ≠ ∞ := by
    rw [hinf]
    exact ((inf_le_left : κ a ⊓ η a ≤ κ a) univ).trans_lt (measure_lt_top _ _) |>.ne
  refine ⟨m, _, _, hκ, hη, fun a ↦ ⟨?_, ?_⟩⟩
  · rw [hθ]
    refine ENNReal.eq_sub_of_add_eq (hfin a) ?_
    rw [add_comm]
    exact congrArg (fun κ : Kernel A Y ↦ κ a univ) hκ
  · rw [hθ, h]
    refine ENNReal.eq_sub_of_add_eq (hfin a) ?_
    rw [add_comm]
    exact congrArg (fun κ : Kernel A Y ↦ κ a univ) hη

/-- **The measurable maximal coupling.** Let `κ` and `η` be finite kernels with the same masses, for
example Markov kernels, to a countably generated space with a measurable diagonal. There is a kernel
`γ` such that every `γ a` is a coupling of `κ a` and `η a`, and the two coordinates differ with half
of the mass of the total variation distance. No coupling has a smaller value. -/
theorem exists_isCoupling_measure_ne_eq [MeasurableEq Y]
    [MeasurableSpace.CountableOrCountablyGenerated A Y] (κ η : Kernel A Y)
    [IsFiniteKernel κ] [IsFiniteKernel η] (h : ∀ a, κ a univ = η a univ) :
    ∃ γ : Kernel A (Y × Y), ∀ a, IsCoupling (γ a) (κ a) (η a) ∧
      γ a {z | z.1 ≠ z.2} = etvDist (κ a) (η a) / 2 := by
  obtain ⟨m, κ', η', hκ, hη, hθ⟩ := exists_add_eq_add_eq_univ_eq_etvDist_div_two κ η h
  have hκ'f : IsFiniteKernel κ' := isFiniteKernel_of_le (ν := κ) fun a ↦ by
    conv_rhs => rw [← hκ]
    exact Measure.le_add_left le_rfl
  have hη'f : IsFiniteKernel η' := isFiniteKernel_of_le (ν := η) fun a ↦ by
    conv_rhs => rw [← hη]
    exact Measure.le_add_left le_rfl
  have hc : Measurable (Function.uncurry fun (a : A) (_ : Y × Y) ↦ (κ' a univ)⁻¹) :=
    ((κ'.measurable_coe .univ).comp measurable_fst).inv
  refine ⟨m.map (fun y ↦ (y, y)) + withDensity (κ' ×ₖ η') fun a _ ↦ (κ' a univ)⁻¹, fun a ↦ ?_⟩
  rw [FunLike.coe_add, Pi.add_apply, map_apply _ (by fun_prop), Kernel.withDensity_apply _ hc,
    MeasureTheory.withDensity_const]
  rw [prod_apply]
  have hρ := isCoupling_inv_smul_prod ((hθ a).1.trans (hθ a).2.symm)
  have hγ : IsCoupling ((m a).map (fun y ↦ (y, y)) + (κ' a univ)⁻¹ • (κ' a).prod (η' a))
      (κ a) (η a) := by
    have hd : IsCoupling ((m a).map fun y ↦ (y, y)) (m a) (m a) :=
      isCoupling_map_prodMk_of_aemeasurable aemeasurable_id' aemeasurable_id' Measure.map_id'
        Measure.map_id'
    rw [← hκ, ← hη]
    exact hd.add hρ
  refine ⟨hγ, le_antisymm ?_ ((TauCeti.exists_isCoupling_measure_ne_eq (h a)).2 _ hγ)⟩
  have hD : MeasurableSet {z : Y × Y | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [_root_.add_apply, Measure.map_apply (by fun_prop) hD, ← (hθ a).1]
  simp only [preimage_ofPred_eq, ne_eq, not_true_eq_false, ofPred_false, measure_empty, zero_add]
  exact (measure_mono (subset_univ _)).trans_eq hρ.measure_univ_left.symm

/-- **A coupling of three kernels, maximal for the neighbours.** The first and the second coordinate
have the laws `κ₁ a` and `κ₂ a` and differ with the least possible probability, and so do the second
and the third with `κ₂ a` and `κ₃ a`. For constant kernels this is the coupling of three laws. -/
theorem exists_isMarkovKernel_isCoupling_isCoupling [StandardBorelSpace Y]
    (κ₁ κ₂ κ₃ : Kernel A Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel κ₃] :
    ∃ K : Kernel A ((Y × Y) × Y), IsMarkovKernel K ∧ ∀ a,
      IsCoupling ((K a).map fun z ↦ (z.1.1, z.1.2)) (κ₁ a) (κ₂ a) ∧
      IsCoupling ((K a).map fun z ↦ (z.1.2, z.2)) (κ₂ a) (κ₃ a) ∧
      K a {z | z.1.1 ≠ z.1.2} = etvDist (κ₁ a) (κ₂ a) / 2 ∧
      K a {z | z.1.2 ≠ z.2} = etvDist (κ₂ a) (κ₃ a) / 2 := by
  obtain ⟨γ, hγ⟩ := exists_isCoupling_measure_ne_eq κ₁ κ₂ (by simp)
  obtain ⟨σ, hσ⟩ := exists_isCoupling_measure_ne_eq κ₂ κ₃ (by simp)
  have hγm : IsMarkovKernel γ := ⟨fun a ↦ ⟨(hγ a).1.measure_univ_left.symm.trans measure_univ⟩⟩
  have hσm : IsMarkovKernel σ := ⟨fun a ↦ ⟨(hσ a).1.measure_univ_left.symm.trans measure_univ⟩⟩
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨0, ⟨fun a ↦ hA.elim a⟩, fun a ↦ hA.elim a⟩
  have : Nonempty Y := nonempty_of_isProbabilityMeasure (κ₁ a₀)
  let K : Kernel A ((Y × Y) × Y) :=
    γ ⊗ₖ (condKernel σ).comap (fun p : A × Y × Y ↦ (p.1, p.2.2)) (by fun_prop)
  have h1 (a) : (K a).map (fun z ↦ (z.1.1, z.1.2)) = γ a := by
    simp only [K, compProd_apply_eq_compProd_sectR]
    exact Measure.fst_compProd _ _
  have h2 (a) : (K a).map (fun z ↦ (z.1.2, z.2)) = σ a := by
    simp only [K, compProd_apply_eq_compProd_sectR]
    refine (map_compProd_prodMkLeft_snd (γ a) ((condKernel σ).sectR a)).trans ?_
    rw [(hγ a).1.snd_eq, ← (hσ a).1.fst_eq,
      show (σ a).fst = fst σ a from (fst_apply σ a).symm, ← compProd_apply_eq_compProd_sectR,
      σ.disintegrate σ.condKernel]
  have hD : MeasurableSet {z : Y × Y | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  refine ⟨K, inferInstance, fun a ↦ ⟨(h1 a).symm ▸ (hγ a).1, (h2 a).symm ▸ (hσ a).1, ?_, ?_⟩⟩
  · rw [← (hγ a).2, ← h1, Measure.map_apply (by fun_prop) hD]
    rfl
  · rw [← (hσ a).2, ← h2, Measure.map_apply (by fun_prop) hD]
    rfl

/-- **One step of the coupling of a Markov chain with an arbitrary process.** The kernel `P` has
the transition probabilities of the chain and satisfies the Doeblin condition: two of them have at
most the total variation distance `1 - α`. Let `a` be the past of both processes, `x a` and `y a`
their last states, and `ν a` the conditional law of the next state of the second process. There are
a next state `X` with the law `P (x a)`, a state `X'` with the law `P (y a)`, and a next state `Y`
with the law `ν a`, which depend measurably on the past, such that `X ≠ X'` and `X' ≠ Y` have the
least possible probabilities. Then `P(X ≠ Y) ≤ √(D(ν a ‖ P (y a)) / 2) + (1 - α) 1_{x a ≠ y a}`. -/
theorem exists_isMarkovKernel_measureReal_ne_le_of_doeblin {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (P : Kernel E E) [IsMarkovKernel P] {α : ℝ}
    (hP : ∀ x x', tvDist (P x) (P x') / 2 ≤ 1 - α) (ν : Kernel A E) [IsMarkovKernel ν]
    {x y : A → E} (hx : Measurable x) (hy : Measurable y) :
    ∃ K : Kernel A ((E × E) × E), IsMarkovKernel K ∧ ∀ a,
      IsCoupling ((K a).map fun z ↦ (z.1.1, z.1.2)) (P (x a)) (P (y a)) ∧
      IsCoupling ((K a).map fun z ↦ (z.1.2, z.2)) (P (y a)) (ν a) ∧
      K a {z | z.1.1 ≠ z.1.2} = etvDist (P (x a)) (P (y a)) / 2 ∧
      K a {z | z.1.2 ≠ z.2} = etvDist (P (y a)) (ν a) / 2 ∧
      (InformationTheory.klDiv (ν a) (P (y a)) ≠ ∞ → (K a).real {z | z.1.1 ≠ z.2} ≤
        √((InformationTheory.klDiv (ν a) (P (y a))).toReal / 2) +
          {a | x a ≠ y a}.indicator (fun _ ↦ 1 - α) a) := by
  obtain ⟨K, hK, h⟩ := exists_isMarkovKernel_isCoupling_isCoupling
    (P.comap x hx) (P.comap y hy) ν
  simp only [comap_apply] at h
  refine ⟨K, hK, fun a ↦ ⟨(h a).1, (h a).2.1, (h a).2.2.1, (h a).2.2.2, fun hν ↦ ?_⟩⟩
  have h1 : (K a).real {z | z.1.1 ≠ z.1.2} = tvDist (P (x a)) (P (y a)) / 2 := by
    simp [measureReal_def, (h a).2.2.1, tvDist]
  have h2 : (K a).real {z | z.1.2 ≠ z.2} = tvDist (ν a) (P (y a)) / 2 := by
    simp [measureReal_def, (h a).2.2.2, tvDist, etvDist_comm]
  have h3 : tvDist (P (x a)) (P (y a)) / 2 ≤ {a | x a ≠ y a}.indicator (fun _ ↦ 1 - α) a := by
    by_cases hxy : x a = y a
    · simp [hxy]
    · rw [indicator_of_mem (by exact hxy)]
      exact hP _ _
  have h4 := tvDist_div_two_le_sqrt_of_klDiv_le (ENNReal.ofReal_toReal hν).ge
  calc (K a).real {z | z.1.1 ≠ z.2}
      ≤ (K a).real ({z | z.1.1 ≠ z.1.2} ∪ {z | z.1.2 ≠ z.2}) :=
        measureReal_mono fun z (hz : z.1.1 ≠ z.2) ↦
          (ne_or_eq z.1.1 z.1.2).imp_right fun (h : z.1.1 = z.1.2) ↦ (h ▸ hz : z.1.2 ≠ z.2)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

end ProbabilityTheory.Kernel
