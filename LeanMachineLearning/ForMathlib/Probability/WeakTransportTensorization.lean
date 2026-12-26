/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.WeakTransportCost
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Tensorization of weak transport inequalities

If the weak transport cost between `P i` and any law `ν` is at most `c * D (ν ‖ P i)` for every
factor, then the sum of these costs over the coordinates satisfies the same bound for
`Measure.pi P` and any law on the product, with the same constant. This holds in both orientations.
When the product measure is the source, the costs have to satisfy Jensen's inequality in the law of
the destination.

## Main results

* `ProbabilityTheory.weakTransportCost_pi_left_le`: the product measure is the source.
* `ProbabilityTheory.weakTransportCost_pi_right_le`: the product measure is the target.

## References

* R. van Handel, *Probability in High Dimension*, Proposition 4.27.
-/

open InformationTheory MeasureTheory Set
open TauCeti (klDiv_compProd_eq_add_lintegral)
open scoped ENNReal

public section

namespace ProbabilityTheory

section Step

variable {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] [StandardBorelSpace Y]
  [Nonempty Y] {G : A → Measure A → ℝ≥0∞} {C : Y → Measure Y → ℝ≥0∞} {P : Measure Y}
  [IsProbabilityMeasure P]
  {μ : Measure A} {Q : Measure (A × Y)} [IsProbabilityMeasure Q] {b : A → ℝ≥0∞}

/-- Adding a coordinate when the product measure is the target: the new coordinate moves
independently of the old ones, given the starting point. -/
private lemma weakTransportCost_prod_right_le [SFinite μ]
    (hG : Measurable fun q : A × ProbabilityMeasure A => G q.1 q.2.toMeasure)
    (hC : Measurable fun q : Y × ProbabilityMeasure Y => C q.1 q.2.toMeasure) (hb : Measurable b)
    (h : ∀ a, weakTransportCost C (Q.condKernel a) P ≤ b a) :
    weakTransportCost (fun z ρ => G z.1 (ρ.map Prod.fst) + C z.2 (ρ.map Prod.snd)) Q (μ.prod P) ≤
      weakTransportCost G Q.fst μ + ∫⁻ a, b a ∂Q.fst := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨η, hη, hsel⟩ := exists_kernel_weakTransportCost_le hC Q.condKernel (Kernel.const A P)
    (ρ := Q.fst) hb h (ENNReal.coe_pos.2 hε)
  simp only [weakTransportCost_def G, ENNReal.iInf_add]
  refine le_iInf₂ fun ξ hξ => le_iInf fun hmarg => ?_
  let ξ' : Kernel (A × Y) A := ξ.comap Prod.fst measurable_fst
  refine (weakTransportCost_le (ξ' ×ₖ η) ?_).trans ?_
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hH : Measurable fun a => ∫⁻ y, f (a, y) ∂P := hf.lintegral_prod_right'
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
      lintegral_prod _ hf.aemeasurable, ← hmarg,
      Measure.lintegral_bind ξ.aemeasurable hH.aemeasurable]
    conv_lhs => rw [← Q.disintegrate Q.condKernel, Measure.lintegral_compProd hf.lintegral_kernel]
    refine lintegral_congr_ae (hsel.mono fun a ha => ?_)
    have hm : Measurable fun q : Y × A => ∫⁻ y, f (q.2, y) ∂η (a, q.1) :=
      Measurable.lintegral_kernel_prod_right'
        (κ := η.comap (fun q : Y × A => (a, q.1)) (by fun_prop)) (f := fun q => f (q.1.2, q.2))
        (by fun_prop)
    simp only [Kernel.prod_apply, lintegral_prod _ hf.aemeasurable]
    refine (lintegral_lintegral_swap (ν := ξ a) (f := fun x a' => ∫⁻ y, f (a', y) ∂η (a, x))
      hm.aemeasurable).trans (lintegral_congr fun a' => ?_)
    rw [← Kernel.const_apply P a, ← ha.1,
      Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop)]
    rfl
  · have hcost (z : A × Y) : G z.1 (((ξ' ×ₖ η) z).map Prod.fst) +
        C z.2 (((ξ' ×ₖ η) z).map Prod.snd) =
        G z.1 (ξ z.1) + C z.2 (η z) := by
      rw [Kernel.prod_apply, Kernel.comap_apply, Measure.map_fst_prod, Measure.map_snd_prod]
      simp only [measure_univ, one_smul]
    have hnew : Measurable fun z : A × Y => C z.2 (η z) :=
      measurable_cost_kernel hC measurable_snd η
    have hold : Measurable fun a => G a (ξ a) := measurable_cost_kernel hG measurable_id ξ
    simp only [hcost]
    rw [lintegral_add_right _ hnew, ← lintegral_map (g := Prod.fst) hold measurable_fst, add_assoc]
    refine add_le_add_right ?_ _
    conv_lhs => rw [← Q.disintegrate Q.condKernel, Measure.lintegral_compProd hnew]
    refine (lintegral_mono_ae (hsel.mono fun a ha => ha.2)).trans_eq ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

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
private lemma lintegral_prod_lintegral_kernel [SFinite μ] (ξ : Kernel A A) [IsMarkovKernel ξ]
    {g : A × Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, ∫⁻ a, g (a, z.2) ∂ξ z.1 ∂μ.prod P = ∫⁻ a, ∫⁻ y, g (a, y) ∂P ∂(ξ ∘ₘ μ) := by
  have hg' : Measurable fun q : (A × Y) × A => g (q.2, q.1.2) := by fun_prop
  rw [lintegral_prod (fun z : A × Y => ∫⁻ a, g (a, z.2) ∂ξ z.1)
      (Measurable.lintegral_kernel_prod_right' (κ := ξ.comap Prod.fst measurable_fst)
        hg').aemeasurable,
    Measure.lintegral_bind ξ.aemeasurable hg.lintegral_prod_right'.aemeasurable]
  exact lintegral_congr fun a => lintegral_lintegral_swap (μ := P) (ν := ξ a)
    (f := fun y a' => g (a', y)) (hg.comp measurable_swap).aemeasurable

/-- Adding a coordinate when the product measure is the source: the new coordinate moves according
to the destination of the old ones, and Jensen's inequality averages over this destination. -/
private lemma weakTransportCost_prod_left_le [SFinite μ]
    (hG : Measurable fun q : A × ProbabilityMeasure A => G q.1 q.2.toMeasure)
    (hC : Measurable fun q : Y × ProbabilityMeasure Y => C q.1 q.2.toMeasure)
    (hJ : ∀ y (m : Measure (ProbabilityMeasure Y)), IsProbabilityMeasure m →
      C y (m.map (↑)).join ≤ ∫⁻ ρ, C y ρ.toMeasure ∂m) (hb : Measurable b)
    (h : ∀ a, weakTransportCost C P (Q.condKernel a) ≤ b a) :
    weakTransportCost (fun z ρ => G z.1 (ρ.map Prod.fst) + C z.2 (ρ.map Prod.snd)) (μ.prod P) Q ≤
      weakTransportCost G μ Q.fst + ∫⁻ a, b a ∂Q.fst := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨η, hη, hsel⟩ := exists_kernel_weakTransportCost_le hC (Kernel.const A P) Q.condKernel
    (ρ := Q.fst) hb h (ENNReal.coe_pos.2 hε)
  simp only [Kernel.const_apply] at hsel
  simp only [weakTransportCost_def G, ENNReal.iInf_add]
  refine le_iInf₂ fun ξ hξ => le_iInf fun hmarg => ?_
  let ξ' : Kernel (A × Y) A := ξ.comap Prod.fst measurable_fst
  let η' : Kernel ((A × Y) × A) Y := η.comap (fun q => (q.2, q.1.2)) (by fun_prop)
  have hswap (g : A × Y → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ z, ∫⁻ a, g (a, z.2) ∂ξ z.1 ∂μ.prod P = ∫⁻ a, ∫⁻ y, g (a, y) ∂P ∂Q.fst :=
    hmarg ▸ lintegral_prod_lintegral_kernel ξ hg
  refine (weakTransportCost_le (ξ' ⊗ₖ η') ?_).trans ?_
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
    simp only [Kernel.lintegral_compProd _ _ _ hf]
    refine (hswap (fun q => ∫⁻ y, f (q.1, y) ∂η q)
      (Measurable.lintegral_kernel_prod_right' (κ := η) (f := fun p => f (p.1.1, p.2))
        (by fun_prop))).trans ?_
    conv_rhs => rw [← Q.disintegrate Q.condKernel, Measure.lintegral_compProd hf]
    refine lintegral_congr_ae (hsel.mono fun a ha => ?_)
    dsimp only
    rw [← ha.1, Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop)]
    rfl
  · have hcost (z : A × Y) : G z.1 (((ξ' ⊗ₖ η') z).map Prod.fst) +
        C z.2 (((ξ' ⊗ₖ η') z).map Prod.snd) ≤
        G z.1 (ξ z.1) + ∫⁻ a, C z.2 (η (a, z.2)) ∂ξ z.1 := by
      have hfst : ((ξ' ⊗ₖ η') z).map Prod.fst = ξ z.1 := by
        rw [← Kernel.fst_apply, Kernel.fst_compProd, Kernel.comap_apply]
      have hsnd : ((ξ' ⊗ₖ η') z).map Prod.snd = η.sectL z.2 ∘ₘ ξ z.1 := by
        refine Measure.ext_of_lintegral _ fun f hf => ?_
        rw [lintegral_map hf measurable_snd,
          Kernel.lintegral_compProd _ _ _ (f := fun q => f q.2) (hf.comp measurable_snd),
          Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
        rfl
      rw [hfst, hsnd]
      exact add_le_add_right (cost_bind_le_lintegral hC (hJ z.2) (η.sectL z.2)) _
    have hnew : Measurable fun q : A × Y => C q.2 (η q) :=
      measurable_cost_kernel hC measurable_snd η
    have hold : Measurable fun a => G a (ξ a) := measurable_cost_kernel hG measurable_id ξ
    refine (lintegral_mono hcost).trans ?_
    rw [lintegral_add_left (f := fun z : A × Y => G z.1 (ξ z.1)) (hold.comp measurable_fst),
      hswap _ hnew, add_assoc]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [lintegral_prod (fun z : A × Y => G z.1 (ξ z.1)) (hold.comp measurable_fst).aemeasurable]
      simp
    · refine (lintegral_mono_ae (hsel.mono fun a ha => ha.2)).trans_eq ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

end Step

/-- The weak transport cost from `P` to `Q`, or from `Q` to `P`. This lets one induction prove both
orientations of the tensorization. -/
private noncomputable def orientedCost {X : Type*} [MeasurableSpace X] (b : Bool)
    (C : X → Measure X → ℝ≥0∞) (P Q : Measure X) : ℝ≥0∞ :=
  match b with
  | true => weakTransportCost C P Q
  | false => weakTransportCost C Q P

private lemma orientedCost_map_le {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    (b : Bool) (C : X' → Measure X' → ℝ≥0∞) (e : X ≃ᵐ X') (P Q : Measure X) :
    orientedCost b C (P.map e) (Q.map e) ≤ orientedCost b (fun x ρ => C (e x) (ρ.map e)) P Q := by
  cases b
  · exact weakTransportCost_map_le C e e Q P
  · exact weakTransportCost_map_le C e e P Q

/-- One more coordinate: the chain rule for the relative entropy adds the bounds. -/
private lemma orientedCost_prod_le {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Y] {G : A → Measure A → ℝ≥0∞} {C : Y → Measure Y → ℝ≥0∞} {P : Measure Y}
    [IsProbabilityMeasure P] {μ : Measure A} [IsFiniteMeasure μ] {Q : Measure (A × Y)}
    [IsProbabilityMeasure Q] {c : ℝ≥0∞} (b : Bool)
    (hG : Measurable fun q : A × ProbabilityMeasure A => G q.1 q.2.toMeasure)
    (hC : Measurable fun q : Y × ProbabilityMeasure Y => C q.1 q.2.toMeasure)
    (hJ : b = true → ∀ y (m : Measure (ProbabilityMeasure Y)), IsProbabilityMeasure m →
      C y (m.map (↑)).join ≤ ∫⁻ ρ, C y ρ.toMeasure ∂m)
    (h : ∀ ν : Measure Y, IsProbabilityMeasure ν → orientedCost b C P ν ≤ c * klDiv ν P)
    (hold : orientedCost b G μ Q.fst ≤ c * klDiv Q.fst μ) :
    orientedCost b (fun z ρ => G z.1 (ρ.map Prod.fst) + C z.2 (ρ.map Prod.snd)) (μ.prod P) Q ≤
      c * klDiv Q (μ.prod P) := by
  have := nonempty_of_isProbabilityMeasure P
  have hk : Measurable fun a => klDiv (Q.condKernel a) P := by
    simpa only [Kernel.const_apply] using Q.condKernel.measurable_klDiv (Kernel.const A P)
  have hchain := klDiv_compProd_eq_add_lintegral (μ := Q.fst) (ν := μ)
    (κ := Q.condKernel) (η := Kernel.const A P)
  simp only [Q.disintegrate Q.condKernel, Measure.compProd_const, Kernel.const_apply] at hchain
  rw [hchain, mul_add, ← lintegral_const_mul c hk]
  refine le_trans ?_ (add_le_add_left hold _)
  cases b
  · exact weakTransportCost_prod_right_le hG hC (hk.const_mul c) fun a => h _ inferInstance
  · exact weakTransportCost_prod_left_le hG hC (hJ rfl) (hk.const_mul c) fun a =>
      h _ inferInstance

section Pi

universe u

variable {ι : Type u} [fi : Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, StandardBorelSpace (α i)] {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]
  {C : ∀ i, α i → Measure (α i) → ℝ≥0∞} {c : ℝ≥0∞}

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

/-- Both orientations of the tensorization, by induction on the coordinates. -/
private lemma orientedCost_pi_le (b : Bool)
    (hC : ∀ i, Measurable fun q : α i × ProbabilityMeasure (α i) => C i q.1 q.2.toMeasure)
    (hJ : b = true → ∀ i y (m : Measure (ProbabilityMeasure (α i))), IsProbabilityMeasure m →
      C i y (m.map (↑)).join ≤ ∫⁻ ρ, C i y ρ.toMeasure ∂m)
    (h : ∀ i (ν : Measure (α i)), IsProbabilityMeasure ν →
      orientedCost b (C i) (P i) ν ≤ c * klDiv ν (P i))
    (Q : Measure (∀ i, α i)) [IsProbabilityMeasure Q] :
    orientedCost b (fun x ρ => ∑ i, C i (x i) (ρ.map fun y => y i)) (Measure.pi P) Q ≤
      c * klDiv Q (Measure.pi P) := by
  revert α
  -- Make the family explicit so elaboration does not introduce it before induction.
  change ∀ (β : ι → Type _), _
  refine Fintype.induction_empty_option ?_ ?_ ?_ ι (h_fintype := fi)
  · intro I J _ f ih β _ _ p _ C hC hJ h q _
    let := Fintype.ofEquiv J f.symm
    let e := MeasurableEquiv.piCongrLeft β f
    have hp := measurePreserving_piCongrLeft p f
    have hq : MeasurePreserving e (q.map e.symm) q := e.symm.measurePreserving_symm q
    have hrec := ih (fun i => β (f i)) (P := fun i => p (f i)) (C := fun i => C (f i))
      (fun i => hC (f i)) (fun hb i => hJ hb (f i)) (fun i => h (f i)) (q.map e.symm)
    rw [← hp.map_eq, ← hq.map_eq, Measure.klDiv_map_measurableEquiv]
    refine (orientedCost_map_le b _ e _ _).trans (le_of_eq_of_le ?_ hrec)
    congr 1
    funext x ρ
    rw [← Equiv.sum_comp f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_map (measurable_pi_apply _) e.measurable]
    congr 2
    · exact MeasurableEquiv.piCongrLeft_apply_apply ..
    · funext y
      exact MeasurableEquiv.piCongrLeft_apply_apply ..
  · intro _ _ _ p _ C _ _ _ q _
    cases b
    · exact (weakTransportCost_le (Kernel.const _ (Measure.pi p)) (by simp)).trans (by simp)
    · exact (weakTransportCost_le (Kernel.const _ q) (by simp)).trans (by simp)
  · intro I _ ih β _ _ p _ C hC hJ h q _
    let e := MeasurableEquiv.piOptionEquivProd β
    have hp := measurePreserving_piOptionEquivProd_symm p
    have hq := e.measurePreserving_symm q
    have hrec := ih (fun i => β (some i)) (P := fun i => p (some i)) (C := fun i => C (some i))
      (fun i => hC (some i)) (fun hb i => hJ hb (some i)) (fun i => h (some i)) (q.map e).fst
    have hprod := orientedCost_prod_le b (measurable_sum_cost_map fun i => hC (some i)) (hC none)
      (fun hb => hJ hb none) (h none) hrec
    rw [← hp.map_eq, ← hq.map_eq, Measure.klDiv_map_measurableEquiv]
    refine (orientedCost_map_le b _ e.symm _ _).trans (le_of_eq_of_le ?_ hprod)
    congr 1
    funext x ρ
    have hm (i : Option I) : (ρ.map e.symm).map (fun y => y i) = ρ.map fun y => e.symm y i :=
      Measure.map_map (measurable_pi_apply i) e.symm.measurable
    simp only [Fintype.sum_option, hm]
    rw [add_comm]
    simp only [e, MeasurableEquiv.piOptionEquivProd_symm_apply_some,
      MeasurableEquiv.piOptionEquivProd_symm_apply_none]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_map (measurable_pi_apply i) measurable_fst]
    rfl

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
      c * klDiv Q (Measure.pi P) :=
  orientedCost_pi_le true hC (fun _ => hJ) h Q

/-- **Tensorization of weak transport inequalities** (van Handel, Proposition 4.27), with the
product measure as the target. -/
theorem weakTransportCost_pi_right_le
    (hC : ∀ i, Measurable fun q : α i × ProbabilityMeasure (α i) => C i q.1 q.2.toMeasure)
    (h : ∀ i (ν : Measure (α i)), IsProbabilityMeasure ν →
      weakTransportCost (C i) ν (P i) ≤ c * klDiv ν (P i))
    (Q : Measure (∀ i, α i)) [IsProbabilityMeasure Q] :
    weakTransportCost (fun x ρ => ∑ i, C i (x i) (ρ.map fun y => y i)) Q (Measure.pi P) ≤
      c * klDiv Q (Measure.pi P) :=
  orientedCost_pi_le false hC (fun hb => absurd hb Bool.false_ne_true) h Q

end Pi

end ProbabilityTheory

end
