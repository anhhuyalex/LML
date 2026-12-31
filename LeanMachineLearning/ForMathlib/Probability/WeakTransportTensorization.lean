/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.TwoSidedTransportCost
public import LeanMachineLearning.ForMathlib.Probability.WeakTransportCost
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Tensorization of weak transport inequalities

If the two-sided weak transport cost between `P i` and any law `ν` is at most `c * D (ν ‖ P i)` for
every factor, then the sum of these costs over the coordinates satisfies the same bound for
`Measure.pi P` and any law on the product, with the same constant. One coupling serves both
directions. The costs of moving from the product measure have to satisfy Jensen's inequality in the
law of the destination.

If one of the two costs is `0`, this is the tensorization of weak transport inequalities in one
direction.

## Main results

* `ProbabilityTheory.twoSidedTransportCost_pi_le`: both directions with one coupling.
* `ProbabilityTheory.weakTransportCost_pi_left_le`: the product measure is the source.
* `ProbabilityTheory.weakTransportCost_pi_right_le`: the product measure is the target.

## References

* R. van Handel, *Probability in High Dimension*, Proposition 4.27.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 8.5.
-/

open InformationTheory MeasureTheory Set
open TauCeti (klDiv_compProd_eq_add_lintegral)
open scoped ENNReal

public section

namespace ProbabilityTheory

section Step

variable {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] [StandardBorelSpace Y]
  [Nonempty Y] {G G' : A → Measure A → ℝ≥0∞} {C C' : Y → Measure Y → ℝ≥0∞} {P : Measure Y}
  [IsProbabilityMeasure P] {μ : Measure A} {Q : Measure (A × Y)} [IsProbabilityMeasure Q]
  {b : A → ℝ≥0∞}

omit [StandardBorelSpace Y] [Nonempty Y] in
/-- Jensen's inequality for a destination which is drawn in two steps: first `a` with the law
`m`, then the destination with the law `κ a`. -/
private lemma cost_bind_le_lintegral {y : Y} {m : Measure A} [IsProbabilityMeasure m]
    (hC : Measurable fun q : Y × ProbabilityMeasure Y => C q.1 q.2.toMeasure)
    (hJ : ∀ m : Measure (ProbabilityMeasure Y), IsProbabilityMeasure m →
      C y (m.map (↑)).join ≤ ∫⁻ ρ, C y ρ.toMeasure ∂m) (κ : Kernel A Y) [IsMarkovKernel κ] :
    C y (κ ∘ₘ m) ≤ ∫⁻ a, C y (κ a) ∂m := by
  let g : A → ProbabilityMeasure Y := fun a => ⟨κ a, inferInstance⟩
  have hg : Measurable g := κ.measurable.subtype_mk
  have hjoin : κ ∘ₘ m = ((m.map g).map (↑)).join := by
    have hval : Measurable (ProbabilityMeasure.toMeasure (Ω := Y)) := measurable_subtypeVal
    rw [Measure.map_map hval hg]
    rfl
  rw [hjoin]
  refine (hJ _ (Measure.isProbabilityMeasure_map_iff hg.aemeasurable |>.2
    inferInstance)).trans_eq ?_
  exact lintegral_map (f := fun ρ : ProbabilityMeasure Y => C y ρ.toMeasure)
    (hC.comp measurable_prodMk_left) hg

omit [StandardBorelSpace Y] [Nonempty Y] in
/-- Moving the first coordinate of a product by a kernel leaves the second one independent. -/
private lemma lintegral_prod_lintegral_kernel (ξ : Kernel A A) [IsMarkovKernel ξ]
    {g : A × Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, ∫⁻ a, g (a, z.2) ∂ξ z.1 ∂μ.prod P = ∫⁻ a, ∫⁻ y, g (a, y) ∂P ∂(ξ ∘ₘ μ) := by
  have hg' : Measurable fun q : (A × Y) × A => g (q.2, q.1.2) := by fun_prop
  rw [lintegral_prod (fun z : A × Y => ∫⁻ a, g (a, z.2) ∂ξ z.1)
      (Measurable.lintegral_kernel_prod_right' (κ := ξ.comap Prod.fst measurable_fst)
        hg').aemeasurable,
    Measure.lintegral_bind ξ.aemeasurable hg.lintegral_prod_right'.aemeasurable]
  exact lintegral_congr fun a => lintegral_lintegral_swap (μ := P) (ν := ξ a)
    (f := fun y a' => g (a', y)) (hg.comp measurable_swap).aemeasurable

omit [StandardBorelSpace Y] [Nonempty Y] in
/-- The cost of a move of two coordinates, when the last one moves according to the destination of
the first one. -/
private lemma cost_compProd_le
    (hC : Measurable fun q : Y × ProbabilityMeasure Y => C q.1 q.2.toMeasure)
    (hJ : ∀ y (m : Measure (ProbabilityMeasure Y)), IsProbabilityMeasure m →
      C y (m.map (↑)).join ≤ ∫⁻ ρ, C y ρ.toMeasure ∂m) (ξ : Kernel A A) [IsMarkovKernel ξ]
    (η : Kernel (A × Y) Y) [IsMarkovKernel η] (z : A × Y) :
    G z.1 (((ξ.comap Prod.fst measurable_fst ⊗ₖ
        η.comap (fun q : (A × Y) × A => (q.2, q.1.2)) (by fun_prop)) z).map Prod.fst) +
      C z.2 (((ξ.comap Prod.fst measurable_fst ⊗ₖ
        η.comap (fun q : (A × Y) × A => (q.2, q.1.2)) (by fun_prop)) z).map Prod.snd) ≤
      G z.1 (ξ z.1) + ∫⁻ a, C z.2 (η (a, z.2)) ∂ξ z.1 := by
  rw [← Kernel.fst_apply, Kernel.fst_compProd, Kernel.comap_apply]
  refine add_le_add_right (le_of_eq_of_le (congrArg (C z.2) ?_)
    (cost_bind_le_lintegral hC (hJ z.2) (η.sectL z.2))) _
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_snd,
    Kernel.lintegral_compProd _ _ _ (f := fun q => f q.2) (hf.comp measurable_snd),
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  rfl

omit [StandardBorelSpace Y] [Nonempty Y] in
/-- The cost of a move of two coordinates which are independent given the starting point. -/
private lemma cost_prod_eq (ξ : Kernel A A) [IsMarkovKernel ξ] (η : Kernel (A × Y) Y)
    [IsMarkovKernel η] (z : A × Y) :
    G z.1 (((ξ.comap Prod.fst measurable_fst ×ₖ η) z).map Prod.fst) +
      C z.2 (((ξ.comap Prod.fst measurable_fst ×ₖ η) z).map Prod.snd) =
      G z.1 (ξ z.1) + C z.2 (η z) := by
  rw [Kernel.prod_apply, Kernel.comap_apply, Measure.map_fst_prod, Measure.map_snd_prod]
  simp only [measure_univ, one_smul]

/-- A coupling of `μ` and `Q.fst`, and couplings of `P` with the conditional laws of the last
coordinate under `Q`, give a coupling of `μ.prod P` and `Q`. The new coordinate moves according to
the destination of the old ones. -/
private lemma compProd_prod_eq_map_swap [SFinite μ] {ξ ξ' : Kernel A A} [IsMarkovKernel ξ]
    [IsMarkovKernel ξ'] {η η' : Kernel (A × Y) Y} [IsMarkovKernel η] [IsMarkovKernel η']
    (h1 : Q.fst ⊗ₘ ξ' = (μ ⊗ₘ ξ).map Prod.swap)
    (h2 : ∀ᵐ a ∂Q.fst, Q.condKernel a ⊗ₘ η'.sectR a = (P ⊗ₘ η.sectR a).map Prod.swap) :
    Q ⊗ₘ (ξ'.comap Prod.fst measurable_fst ×ₖ η') =
      ((μ.prod P) ⊗ₘ (ξ.comap Prod.fst measurable_fst ⊗ₖ
        η.comap (fun q : (A × Y) × A => (q.2, q.1.2)) (by fun_prop))).map Prod.swap := by
  refine compProd_eq_map_swap_iff.2 fun f hf => ?_
  have hH : Measurable fun q : (A × A) × Y =>
      ∫⁻ y', f ((q.1.1, q.2), (q.1.2, y')) ∂η (q.1.2, q.2) :=
    Measurable.lintegral_kernel_prod_right' (κ := η.comap (fun q : (A × A) × Y => (q.1.2, q.2))
      (by fun_prop)) (f := fun p => f ((p.1.1.1, p.1.2), (p.1.1.2, p.2))) (by fun_prop)
  have hleft (z : A × Y) : ∫⁻ w, f (z, w) ∂(ξ.comap Prod.fst measurable_fst ⊗ₖ
      η.comap (fun q : (A × Y) × A => (q.2, q.1.2)) (by fun_prop)) z =
      ∫⁻ a', ∫⁻ y', f ((z.1, z.2), (a', y')) ∂η (a', z.2) ∂ξ z.1 :=
    Kernel.lintegral_compProd _ _ _ (hf.comp measurable_prodMk_left)
  have hright (w : A × Y) : ∫⁻ z, f (z, w) ∂(ξ'.comap Prod.fst measurable_fst ×ₖ η') w =
      ∫⁻ a, ∫⁻ y, f ((a, y), w) ∂η' w ∂ξ' w.1 := by
    rw [Kernel.prod_apply, lintegral_prod (fun z => f (z, w))
      (hf.comp measurable_prodMk_right).aemeasurable]
    rfl
  have hR : Measurable fun w : A × Y => ∫⁻ z, f (z, w)
      ∂(ξ'.comap Prod.fst measurable_fst ×ₖ η') w :=
    Measurable.lintegral_kernel_prod_left' (f := f) hf
  have hswap (a : A) : ∫⁻ y, ∫⁻ a', ∫⁻ y', f ((a, y), (a', y')) ∂η (a', y) ∂ξ a ∂P =
      ∫⁻ a', ∫⁻ y, ∫⁻ y', f ((a, y), (a', y')) ∂η (a', y) ∂P ∂ξ a :=
    lintegral_lintegral_swap (f := fun y a' => ∫⁻ y', f ((a, y), (a', y')) ∂η (a', y))
      (hH.comp (by fun_prop : Measurable fun q : Y × A => ((a, q.2), q.1))).aemeasurable
  have hL : Measurable fun z : A × Y => ∫⁻ a', ∫⁻ y', f (z, (a', y')) ∂η (a', z.2) ∂ξ z.1 := by
    simpa only [hleft] using Measurable.lintegral_kernel_prod_right' (κ := ξ.comap Prod.fst
      measurable_fst ⊗ₖ η.comap (fun q : (A × Y) × A => (q.2, q.1.2)) (by fun_prop)) hf
  simp only [hleft]
  rw [lintegral_prod _ hL.aemeasurable]
  simp only [hswap]
  refine (compProd_eq_map_swap_iff.1 h1 (fun q => ∫⁻ y, ∫⁻ y', f ((q.1, y), (q.2, y'))
    ∂η (q.2, y) ∂P) hH.lintegral_prod_right').trans ?_
  conv_rhs => rw [← Q.disintegrate Q.condKernel, Measure.lintegral_compProd hR]
  refine lintegral_congr_ae (h2.mono fun a' ha' => ?_)
  simp only [hright]
  have hη' : Measurable fun q : A × Y => ∫⁻ y, f ((q.1, y), (a', q.2)) ∂η' (a', q.2) :=
    Measurable.lintegral_kernel_prod_right' (κ := η'.comap (fun q : A × Y => (a', q.2))
      (by fun_prop)) (f := fun p => f ((p.1.1, p.2), (a', p.1.2))) (by fun_prop)
  rw [← lintegral_lintegral_swap (f := fun a y' => ∫⁻ y, f ((a, y), (a', y')) ∂η' (a', y'))
    hη'.aemeasurable]
  exact lintegral_congr fun a => compProd_eq_map_swap_iff.1 ha'
    (fun q => f ((a, q.1), (a', q.2))) (by fun_prop)

/-- Adding a coordinate: the new coordinate moves according to the destination of the old ones, and
Jensen's inequality averages the cost over this destination. In the other direction the new
coordinate moves independently of the old ones, given the starting point. -/
private lemma twoSidedTransportCost_prod_le [SFinite μ]
    (hG : Measurable fun q : A × ProbabilityMeasure A => G q.1 q.2.toMeasure)
    (hG' : Measurable fun q : A × ProbabilityMeasure A => G' q.1 q.2.toMeasure)
    (hC : Measurable fun q : Y × ProbabilityMeasure Y => C q.1 q.2.toMeasure)
    (hC' : Measurable fun q : Y × ProbabilityMeasure Y => C' q.1 q.2.toMeasure)
    (hJ : ∀ y (m : Measure (ProbabilityMeasure Y)), IsProbabilityMeasure m →
      C y (m.map (↑)).join ≤ ∫⁻ ρ, C y ρ.toMeasure ∂m) (hb : Measurable b)
    (h : ∀ a, twoSidedTransportCost C C' P (Q.condKernel a) ≤ b a) :
    twoSidedTransportCost (fun z ρ => G z.1 (ρ.map Prod.fst) + C z.2 (ρ.map Prod.snd))
        (fun z ρ => G' z.1 (ρ.map Prod.fst) + C' z.2 (ρ.map Prod.snd)) (μ.prod P) Q ≤
      twoSidedTransportCost G G' μ Q.fst + ∫⁻ a, b a ∂Q.fst := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨η, η', hη, hη', hsel⟩ := exists_kernel_twoSidedTransportCost_le hC hC'
    (Kernel.const A P) Q.condKernel (ρ := Q.fst) hb h (ENNReal.coe_pos.2 hε)
  simp only [Kernel.const_apply] at hsel
  simp only [twoSidedTransportCost_def G, ENNReal.iInf_add]
  refine le_iInf₂ fun ξ ξ' => le_iInf₂ fun hξ hξ' => le_iInf fun hcoup => ?_
  refine (twoSidedTransportCost_le _ _ (compProd_prod_eq_map_swap hcoup
    (hsel.mono fun a ha => ha.1))).trans ?_
  have hnew : Measurable fun q : A × Y => C q.2 (η q) :=
    measurable_cost_kernel hC measurable_snd η
  have hnew' : Measurable fun q : A × Y => C' q.2 (η' q) :=
    measurable_cost_kernel hC' measurable_snd η'
  have hold : Measurable fun a => G a (ξ a) := measurable_cost_kernel hG measurable_id ξ
  have hold' : Measurable fun a => G' a (ξ' a) := measurable_cost_kernel hG' measurable_id ξ'
  have h1 := lintegral_mono (μ := μ.prod P) (cost_compProd_le (G := G) hC hJ ξ η)
  rw [lintegral_add_left (f := fun z : A × Y => G z.1 (ξ z.1)) (hold.comp measurable_fst),
    lintegral_prod_lintegral_kernel ξ hnew, comp_eq_of_compProd_eq_map_swap hcoup,
    lintegral_prod (fun z : A × Y => G z.1 (ξ z.1)) (hold.comp measurable_fst).aemeasurable] at h1
  simp only [lintegral_const, measure_univ, mul_one] at h1
  have h2 : ∫⁻ z, G' z.1 (ξ' z.1) + C' z.2 (η' z) ∂Q =
      ∫⁻ a, G' a (ξ' a) ∂Q.fst + ∫⁻ a, ∫⁻ y, C' y (η' (a, y)) ∂Q.condKernel a ∂Q.fst := by
    rw [lintegral_add_right _ hnew', Measure.fst, lintegral_map hold' measurable_fst]
    congr 1
    conv_lhs => rw [← Q.disintegrate Q.condKernel, Measure.lintegral_compProd hnew']
    rfl
  have h3 := lintegral_mono_ae (hsel.mono fun a ha => ha.2)
  rw [lintegral_add_right _ measurable_const, lintegral_add_left hnew.lintegral_prod_right'] at h3
  rw [lintegral_const, measure_univ, mul_one] at h3
  simp only [cost_prod_eq]
  rw [h2]
  refine (add_le_add_left h1 _).trans ?_
  rw [add_add_add_comm, add_assoc (_ + _) (∫⁻ a, b a ∂Q.fst)]
  exact add_le_add_right h3 _

end Step

/-- One more coordinate: the chain rule for the relative entropy adds the bounds. -/
private lemma twoSidedTransportCost_prod_le_klDiv {A Y : Type*} [MeasurableSpace A]
    [MeasurableSpace Y] [StandardBorelSpace Y] {G G' : A → Measure A → ℝ≥0∞}
    {C C' : Y → Measure Y → ℝ≥0∞} {P : Measure Y} [IsProbabilityMeasure P] {μ : Measure A}
    [IsFiniteMeasure μ] {Q : Measure (A × Y)} [IsProbabilityMeasure Q] {c : ℝ≥0∞}
    (hG : Measurable fun q : A × ProbabilityMeasure A => G q.1 q.2.toMeasure)
    (hG' : Measurable fun q : A × ProbabilityMeasure A => G' q.1 q.2.toMeasure)
    (hC : Measurable fun q : Y × ProbabilityMeasure Y => C q.1 q.2.toMeasure)
    (hC' : Measurable fun q : Y × ProbabilityMeasure Y => C' q.1 q.2.toMeasure)
    (hJ : ∀ y (m : Measure (ProbabilityMeasure Y)), IsProbabilityMeasure m →
      C y (m.map (↑)).join ≤ ∫⁻ ρ, C y ρ.toMeasure ∂m)
    (h : ∀ ν : Measure Y, IsProbabilityMeasure ν →
      twoSidedTransportCost C C' P ν ≤ c * klDiv ν P)
    (hold : twoSidedTransportCost G G' μ Q.fst ≤ c * klDiv Q.fst μ) :
    twoSidedTransportCost (fun z ρ => G z.1 (ρ.map Prod.fst) + C z.2 (ρ.map Prod.snd))
        (fun z ρ => G' z.1 (ρ.map Prod.fst) + C' z.2 (ρ.map Prod.snd)) (μ.prod P) Q ≤
      c * klDiv Q (μ.prod P) := by
  have := nonempty_of_isProbabilityMeasure P
  have hk : Measurable fun a => klDiv (Q.condKernel a) P := by
    simpa only [Kernel.const_apply] using Q.condKernel.measurable_klDiv (Kernel.const A P)
  have hchain := klDiv_compProd_eq_add_lintegral (μ := Q.fst) (ν := μ)
    (κ := Q.condKernel) (η := Kernel.const A P)
  simp only [Q.disintegrate Q.condKernel, Measure.compProd_const, Kernel.const_apply] at hchain
  rw [hchain, mul_add, ← lintegral_const_mul c hk]
  exact (twoSidedTransportCost_prod_le hG hG' hC hC' hJ (hk.const_mul c) fun a =>
    h _ inferInstance).trans (add_le_add_left hold _)

section Pi

universe u

variable {ι : Type u} [fi : Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, StandardBorelSpace (α i)] {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]
  {C D : ∀ i, α i → Measure (α i) → ℝ≥0∞} {c : ℝ≥0∞}

omit [∀ i, StandardBorelSpace (α i)] in
/-- The total cost of the coordinates is measurable on probability measures. -/
private lemma measurable_sum_cost_map
    (hC : ∀ i, Measurable fun q : α i × ProbabilityMeasure (α i) => C i q.1 q.2.toMeasure) :
    Measurable fun q : (∀ i, α i) × ProbabilityMeasure (∀ i, α i) =>
      ∑ i, C i (q.1 i) (q.2.toMeasure.map fun y => y i) := by
  let K : Kernel ((∀ i, α i) × ProbabilityMeasure (∀ i, α i)) (∀ i, α i) :=
    ⟨fun q => q.2.toMeasure, measurable_subtypeVal.comp measurable_snd⟩
  have hK : IsMarkovKernel K := ⟨fun q => inferInstanceAs (IsProbabilityMeasure q.2.toMeasure)⟩
  refine Finset.measurable_sum _ fun i _ => ?_
  have hi : Measurable fun y : ∀ i, α i => y i := measurable_pi_apply i
  have hKi : IsMarkovKernel (K.map fun y => y i) := Kernel.IsMarkovKernel.map _ hi
  have h := measurable_cost_kernel (hC i) (hi.comp measurable_fst) (K.map fun y => y i)
  simp only [Kernel.map_apply _ hi] at h
  exact h

/-- The total cost of the coordinates after a change of the index type. -/
private lemma sum_cost_map_piCongrLeft {I J : Type*} [Fintype I] [Fintype J] {β : J → Type*}
    [∀ i, MeasurableSpace (β i)] (f : I ≃ J) (C : ∀ i, β i → Measure (β i) → ℝ≥0∞)
    (x : ∀ i, β (f i)) (ρ : Measure (∀ i, β (f i))) :
    ∑ i, C i (MeasurableEquiv.piCongrLeft β f x i)
        ((ρ.map (MeasurableEquiv.piCongrLeft β f)).map fun y => y i) =
      ∑ i, C (f i) (x i) (ρ.map fun y => y i) := by
  rw [← Equiv.sum_comp f]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_map (measurable_pi_apply _) (MeasurableEquiv.measurable _)]
  congr 2
  · exact MeasurableEquiv.piCongrLeft_apply_apply ..
  · funext y
    exact MeasurableEquiv.piCongrLeft_apply_apply ..

/-- The total cost of the coordinates, with one coordinate split off. -/
private lemma sum_cost_map_piOptionEquivProd_symm {I : Type*} [Fintype I] {β : Option I → Type*}
    [∀ i, MeasurableSpace (β i)] (C : ∀ i, β i → Measure (β i) → ℝ≥0∞)
    (x : (∀ i, β (some i)) × β none) (ρ : Measure ((∀ i, β (some i)) × β none)) :
    ∑ i, C i ((MeasurableEquiv.piOptionEquivProd β).symm x i)
        ((ρ.map (MeasurableEquiv.piOptionEquivProd β).symm).map fun y => y i) =
      ∑ i, C (some i) (x.1 i) ((ρ.map Prod.fst).map fun y => y i) +
        C none x.2 (ρ.map Prod.snd) := by
  have hm (i : Option I) : (ρ.map (MeasurableEquiv.piOptionEquivProd β).symm).map (fun y => y i) =
      ρ.map fun y => (MeasurableEquiv.piOptionEquivProd β).symm y i :=
    Measure.map_map (measurable_pi_apply i) (MeasurableEquiv.measurable _)
  simp only [Fintype.sum_option, hm]
  rw [add_comm]
  simp only [MeasurableEquiv.piOptionEquivProd_symm_apply_some,
    MeasurableEquiv.piOptionEquivProd_symm_apply_none]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_map (measurable_pi_apply i) measurable_fst]
  rfl

/-- **Tensorization of two-sided transport inequalities**: if the two-sided transport cost between
`P i` and any law `ν` is at most `c * D (ν ‖ P i)` for every `i`, then the sum of the costs over the
coordinates satisfies this bound for the product measure, with one coupling for both directions. The
costs of moving from the product measure satisfy Jensen's inequality in the law of the
destination. -/
theorem twoSidedTransportCost_pi_le
    (hC : ∀ i, Measurable fun q : α i × ProbabilityMeasure (α i) => C i q.1 q.2.toMeasure)
    (hD : ∀ i, Measurable fun q : α i × ProbabilityMeasure (α i) => D i q.1 q.2.toMeasure)
    (hJ : ∀ i y (m : Measure (ProbabilityMeasure (α i))), IsProbabilityMeasure m →
      C i y (m.map (↑)).join ≤ ∫⁻ ρ, C i y ρ.toMeasure ∂m)
    (h : ∀ i (ν : Measure (α i)), IsProbabilityMeasure ν →
      twoSidedTransportCost (C i) (D i) (P i) ν ≤ c * klDiv ν (P i))
    (Q : Measure (∀ i, α i)) [IsProbabilityMeasure Q] :
    twoSidedTransportCost (fun x ρ => ∑ i, C i (x i) (ρ.map fun y => y i))
        (fun x ρ => ∑ i, D i (x i) (ρ.map fun y => y i)) (Measure.pi P) Q ≤
      c * klDiv Q (Measure.pi P) := by
  revert α
  -- Make the family explicit so elaboration does not introduce it before induction.
  change ∀ (β : ι → Type _), _
  refine Fintype.induction_empty_option ?_ ?_ ?_ ι (h_fintype := fi)
  · intro I J _ f ih β _ _ p _ C D hC hD hJ h q _
    let := Fintype.ofEquiv J f.symm
    let e := MeasurableEquiv.piCongrLeft β f
    have hp := measurePreserving_piCongrLeft p f
    have hq : MeasurePreserving e (q.map e.symm) q := e.symm.measurePreserving_symm q
    have hrec := ih (fun i => β (f i)) (P := fun i => p (f i)) (C := fun i => C (f i))
      (D := fun i => D (f i))
      (fun i => hC (f i)) (fun i => hD (f i)) (fun i => hJ (f i)) (fun i => h (f i))
      (q.map e.symm)
    rw [← hp.map_eq, ← hq.map_eq, Measure.klDiv_map_measurableEquiv]
    refine (twoSidedTransportCost_map_le _ _ e e _ _).trans (le_of_eq_of_le ?_ hrec)
    simp only [e, sum_cost_map_piCongrLeft]
  · intro _ _ _ p _ C D _ _ _ _ q _
    exact (twoSidedTransportCost_le (Kernel.const _ q) (Kernel.const _ (Measure.pi p))
      (by simp [Measure.prod_swap])).trans (by simp)
  · intro I _ ih β _ _ p _ C D hC hD hJ h q _
    let e := MeasurableEquiv.piOptionEquivProd β
    have hp := measurePreserving_piOptionEquivProd_symm p
    have hq := e.measurePreserving_symm q
    have hrec := ih (fun i => β (some i)) (P := fun i => p (some i)) (C := fun i => C (some i))
      (D := fun i => D (some i))
      (fun i => hC (some i)) (fun i => hD (some i)) (fun i => hJ (some i))
      (fun i => h (some i)) (q.map e).fst
    have hprod := twoSidedTransportCost_prod_le_klDiv
      (measurable_sum_cost_map fun i => hC (some i)) (measurable_sum_cost_map fun i => hD (some i))
      (hC none) (hD none) (hJ none) (h none) hrec
    rw [← hp.map_eq, ← hq.map_eq, Measure.klDiv_map_measurableEquiv]
    refine (twoSidedTransportCost_map_le _ _ e.symm e.symm _ _).trans (le_of_eq_of_le ?_ hprod)
    simp only [e, sum_cost_map_piOptionEquivProd_symm]

/-- **Tensorization of weak transport inequalities** (van Handel, Proposition 4.27), with the
product measure as the source. The costs satisfy Jensen's inequality in the law of the
destination. -/
theorem weakTransportCost_pi_left_le
    (hC : ∀ i, Measurable fun q : α i × ProbabilityMeasure (α i) => C i q.1 q.2.toMeasure)
    (hJ : ∀ i y (m : Measure (ProbabilityMeasure (α i))), IsProbabilityMeasure m →
      C i y (m.map (↑)).join ≤ ∫⁻ ρ, C i y ρ.toMeasure ∂m)
    (h : ∀ i (ν : Measure (α i)), IsProbabilityMeasure ν →
      weakTransportCost (C i) (P i) ν ≤ c * klDiv ν (P i))
    (Q : Measure (∀ i, α i)) [IsProbabilityMeasure Q] :
    weakTransportCost (fun x ρ => ∑ i, C i (x i) (ρ.map fun y => y i)) (Measure.pi P) Q ≤
      c * klDiv Q (Measure.pi P) := by
  rw [← twoSidedTransportCost_zero_right]
  simpa only [Finset.sum_const_zero] using twoSidedTransportCost_pi_le (D := fun _ _ _ => 0) hC
    (fun _ => measurable_const) hJ
    (fun i ν hν => (twoSidedTransportCost_zero_right (C i) (P i) ν).trans_le (h i ν hν)) Q

/-- **Tensorization of weak transport inequalities** (van Handel, Proposition 4.27), with the
product measure as the target. -/
theorem weakTransportCost_pi_right_le
    (hC : ∀ i, Measurable fun q : α i × ProbabilityMeasure (α i) => C i q.1 q.2.toMeasure)
    (h : ∀ i (ν : Measure (α i)), IsProbabilityMeasure ν →
      weakTransportCost (C i) ν (P i) ≤ c * klDiv ν (P i))
    (Q : Measure (∀ i, α i)) [IsProbabilityMeasure Q] :
    weakTransportCost (fun x ρ => ∑ i, C i (x i) (ρ.map fun y => y i)) Q (Measure.pi P) ≤
      c * klDiv Q (Measure.pi P) := by
  rw [← twoSidedTransportCost_zero_left]
  simpa only [Finset.sum_const_zero] using twoSidedTransportCost_pi_le (C := fun _ _ _ => 0)
    (fun _ => measurable_const) hC (fun _ _ _ _ => zero_le)
    (fun i ν hν => (twoSidedTransportCost_zero_left (C i) (P i) ν).trans_le (h i ν hν)) Q

end Pi

end ProbabilityTheory

end
