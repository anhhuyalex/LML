/-
Copyright (c) 2026 The Tau Ceti contributors and LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.Kernel
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralJensen

/-!
# Tensorization of transportation cost inequalities

Let `φ i` be convex and lower semicontinuous on `[0, ∞]` and suppose that every law `ν`
on the `i`-th factor has couplings `π` with `P i` for which `φ i (∫⁻ w i dπ)` is at most
`c * D (ν ‖ P i)`, up to an arbitrarily small error. Then every law `Q` on the product has
couplings with `Measure.pi P` for which `∑ i, φ i (∫⁻ w i (x i, y i) dπ)` is at most
`c * D (Q ‖ Measure.pi P)`, up to an arbitrarily small error.

The proof adapts Tau Ceti's `TauCeti.sum_sq_transport_pi_le`, which is the case
`φ i t = C * t ^ 2`. The case `φ i t = t` is the tensorization of the quadratic transportation
inequality.

## Main results

* `MeasureTheory.iInf_sum_comp_lintegral_pi_le_mul_klDiv`: the tensorization theorem.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 4.15.
-/

open InformationTheory MeasureTheory ProbabilityTheory Set
open TauCeti (IsCoupling isCoupling_prod klDiv_compProd_eq_add_lintegral)
open scoped ENNReal NNReal

public section

namespace MeasureTheory

section Step

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : Measure Y} [IsProbabilityMeasure P] {w : Y × Y → ℝ≥0∞} {φ : ℝ≥0∞ → ℝ≥0∞} {c ε : ℝ≥0∞}

/-- Select conditional couplings up to an additive error, and average with Jensen's inequality. -/
private lemma exists_kernel_comp_lintegral_le (hφ : ConvexOn ℝ≥0 univ φ)
    (hlsc : LowerSemicontinuous φ) (hw : Measurable w)
    (h : ∀ ν : Measure Y, IsProbabilityMeasure ν →
      ⨅ π, ⨅ _ : IsCoupling π P ν, φ (∫⁻ z, w z ∂π) ≤ c * klDiv ν P)
    {μ : Measure X} [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] (hε : 0 < ε) :
    ∃ ξ : Kernel X (Y × Y), IsMarkovKernel ξ ∧ (∀ᵐ x ∂μ, IsCoupling (ξ x) P (κ x)) ∧
      φ (∫⁻ x, ∫⁻ z, w z ∂ξ x ∂μ) ≤ c * (∫⁻ x, klDiv (κ x) P ∂μ) + ε := by
  have hk : Measurable fun x => klDiv (κ x) P := by
    simpa only [Kernel.const_apply] using κ.measurable_klDiv (Kernel.const X P)
  let R := fun x (π : Measure (Y × Y)) => φ (∫⁻ z, w z ∂π) ≤ c * klDiv (κ x) P + ε
  have hR : MeasurableSet {p : X × ProbabilityMeasure (Y × Y) | R p.1 p.2.toMeasure} := by
    have hc : Measurable fun π : ProbabilityMeasure (Y × Y) => ∫⁻ z, w z ∂π.toMeasure :=
      (Measure.measurable_lintegral hw).comp measurable_subtypeVal
    exact measurableSet_le (hlsc.measurable.comp (hc.comp measurable_snd))
      (((hk.comp measurable_fst).const_mul c).add measurable_const)
  obtain ⟨ξ, hξ, hsel⟩ := (Kernel.const X P).exists_ae_isCoupling_and κ (μ := μ) hR (by
    refine .of_forall fun x => ?_
    rw [Kernel.const_apply]
    by_cases htop : c * klDiv (κ x) P = ∞
    · exact ⟨_, isCoupling_prod P (κ x), by simp [R, htop]⟩
    have hlt := (h (κ x) inferInstance).trans_lt (ENNReal.lt_add_right htop hε.ne')
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨π, hπ, hcost⟩ := hlt
    exact ⟨π, hπ, hcost.le⟩)
  simp only [Kernel.const_apply] at hsel
  refine ⟨ξ, hξ, hsel.mono fun _ hx => hx.1, ?_⟩
  refine (hφ.map_lintegral_le hlsc hw.lintegral_kernel.aemeasurable).trans ?_
  refine (lintegral_mono_ae (hsel.mono fun _ hx => hx.2)).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul c hk]
  rw [lintegral_const, measure_univ, mul_one]

/-- Extend a coupling of the first marginals, keeping it unchanged on the old coordinates. -/
private lemma exists_isCoupling_prod_comp_lintegral_le (hφ : ConvexOn ℝ≥0 univ φ)
    (hlsc : LowerSemicontinuous φ) (hw : Measurable w)
    (h : ∀ ν : Measure Y, IsProbabilityMeasure ν →
      ⨅ π, ⨅ _ : IsCoupling π P ν, φ (∫⁻ z, w z ∂π) ≤ c * klDiv ν P)
    {μ ν : Measure X} [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] {π : Measure (X × X)} (hπ : IsCoupling π μ ν)
    (hε : 0 < ε) :
    ∃ γ, IsCoupling γ (μ.prod P) (ν ⊗ₘ κ) ∧ γ.map (Prod.map Prod.fst Prod.fst) = π ∧
      φ (∫⁻ z, w (z.1.2, z.2.2) ∂γ) ≤ c * (∫⁻ x, klDiv (κ x) P ∂ν) + ε := by
  have := hπ.isProbabilityMeasure_of_right
  have := hπ.swap.isProbabilityMeasure_right
  obtain ⟨ξ, hξ, hcouple, hcost⟩ :=
    exists_kernel_comp_lintegral_le hφ hlsc hw h (μ := ν) κ hε
  have hγ := hπ.compProd (κ := Kernel.const X P) (η := κ)
    (ξ := ξ.comap Prod.snd measurable_snd) (by
      filter_upwards [hπ.measurePreserving_snd.quasiMeasurePreserving.ae hcouple] with z hz
      rw [Kernel.comap_apply, Kernel.const_apply]
      exact hz)
  rw [Measure.compProd_const] at hγ
  refine ⟨_, hγ, Measure.map_prodMap_fst_fst_map_compProd _ _, ?_⟩
  have hm : Measurable fun z : (X × Y) × X × Y => w (z.1.2, z.2.2) := by fun_prop
  rw [lintegral_map hm (by fun_prop)]
  simp only [Prod.mk.eta]
  rw [Measure.lintegral_compProd (f := fun z => w z.2) (hw.comp measurable_snd)]
  simp only [Kernel.comap_apply]
  rwa [hπ.lintegral_comp_snd hw.lintegral_kernel.aemeasurable]

/-- The induction step: the cost of the old coordinates depends only on their joint marginal. -/
private lemma iInf_add_comp_lintegral_prod_le (hφ : ConvexOn ℝ≥0 univ φ)
    (hlsc : LowerSemicontinuous φ) (hw : Measurable w)
    (h : ∀ ν : Measure Y, IsProbabilityMeasure ν →
      ⨅ π, ⨅ _ : IsCoupling π P ν, φ (∫⁻ z, w z ∂π) ≤ c * klDiv ν P)
    {μ : Measure X} [IsFiniteMeasure μ] (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (F : Measure (X × X) → ℝ≥0∞)
    (hF : ⨅ π, ⨅ _ : IsCoupling π μ Q.fst, F π ≤ c * klDiv Q.fst μ) :
    ⨅ γ, ⨅ _ : IsCoupling γ (μ.prod P) Q, F (γ.map (Prod.map Prod.fst Prod.fst)) +
      φ (∫⁻ z, w (z.1.2, z.2.2) ∂γ) ≤ c * klDiv Q (μ.prod P) := by
  have := nonempty_of_isProbabilityMeasure P
  have hchain := klDiv_compProd_eq_add_lintegral (μ := Q.fst) (ν := μ)
    (κ := Q.condKernel) (η := Kernel.const X P)
  simp only [Q.disintegrate Q.condKernel, Measure.compProd_const, Kernel.const_apply] at hchain
  rw [hchain, mul_add]
  refine le_trans ?_ (add_le_add_left hF _)
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun π hπ => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨γ, hγ, hfst, hcost⟩ := exists_isCoupling_prod_comp_lintegral_le hφ hlsc hw h
    Q.condKernel hπ (ENNReal.coe_pos.mpr hδ)
  rw [Q.disintegrate Q.condKernel] at hγ
  refine iInf₂_le_of_le γ hγ ?_
  rw [hfst, add_assoc]
  exact add_le_add_right hcost _

end Step

/-- Transfer of a bound for the integrals of measurable costs along measure preserving maps. -/
private lemma iInf_lintegral_map_le {ι X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] {μ : Measure X} {ν : Measure Y} {μ' : Measure X'}
    {ν' : Measure Y'} {π : Measure (X × Y)} (hπ : IsCoupling π μ ν) {f : X → X'} {g : Y → Y'}
    (hf : MeasurePreserving f μ μ') (hg : MeasurePreserving g ν ν') {w : ι → X' × Y' → ℝ≥0∞}
    (hw : ∀ i, Measurable (w i)) (F : (ι → ℝ≥0∞) → ℝ≥0∞) :
    ⨅ γ, ⨅ _ : IsCoupling γ μ' ν', F (fun i => ∫⁻ z, w i z ∂γ) ≤
      F fun i => ∫⁻ z, w i (f z.1, g z.2) ∂π := by
  have hγ := hπ.map hf.measurable hg.measurable
  rw [hf.map_eq, hg.map_eq] at hγ
  refine iInf₂_le_of_le _ hγ (le_of_eq (congrArg F (funext fun i => ?_)))
  exact lintegral_map (hw i) (hf.measurable.prodMap hg.measurable)

universe u

variable {ι : Type u} [fi : Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, StandardBorelSpace (α i)] {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]
  {w : ∀ i, α i × α i → ℝ≥0∞} {φ : ι → ℝ≥0∞ → ℝ≥0∞} {c : ℝ≥0∞}

/-- **Tensorization of transportation cost inequalities** (Marton; van Handel, Theorem 4.15).
If each factor satisfies `inf φ i (∫⁻ w i dπ) ≤ c * D (ν ‖ P i)` for all laws `ν`, the infimum
being over the couplings of `P i` and `ν`, then the product satisfies the inequality for the sum
over the coordinates, with a single coupling and the same constant. -/
theorem iInf_sum_comp_lintegral_pi_le_mul_klDiv (hφ : ∀ i, ConvexOn ℝ≥0 univ (φ i))
    (hlsc : ∀ i, LowerSemicontinuous (φ i))
    (hw : ∀ i, Measurable (w i))
    (h : ∀ i (ν : Measure (α i)), IsProbabilityMeasure ν →
      ⨅ π, ⨅ _ : IsCoupling π (P i) ν, φ i (∫⁻ z, w i z ∂π) ≤ c * klDiv ν (P i))
    (Q : Measure (∀ i, α i)) [IsProbabilityMeasure Q] :
    ⨅ π, ⨅ _ : IsCoupling π (Measure.pi P) Q,
      ∑ i, φ i (∫⁻ z, w i (z.1 i, z.2 i) ∂π) ≤ c * klDiv Q (Measure.pi P) := by
  revert α φ
  -- Make the family explicit so elaboration does not introduce it before induction.
  change ∀ (β : ι → Type _), _
  refine Fintype.induction_empty_option ?_ ?_ ?_ ι (h_fintype := fi)
  · -- Transfer the bound along a reindexing of the coordinates.
    intro I J _ f ih β _ _ p _ v φ hφ hlsc hv h q _
    let := Fintype.ofEquiv J f.symm
    let e := MeasurableEquiv.piCongrLeft β f
    have hp := measurePreserving_piCongrLeft p f
    have hq : MeasurePreserving e (q.map e.symm) q := e.symm.measurePreserving_symm q
    have hrec := ih (fun i => β (f i)) (P := fun i => p (f i)) (w := fun i => v (f i))
      (φ := fun i => φ (f i)) (fun i => hφ (f i)) (fun i => hlsc (f i))
      (fun i => hv (f i)) (fun i => h (f i)) (q.map e.symm)
    conv_rhs => rw [← hp.map_eq, ← hq.map_eq, Measure.klDiv_map_measurableEquiv]
    refine le_trans (le_iInf₂ fun π hπ => ?_) hrec
    refine (iInf_lintegral_map_le hπ hp hq (w := fun i z => v i (z.1 i, z.2 i))
      (fun i => (hv i).comp (by fun_prop)) fun a => ∑ i, φ i (a i)).trans_eq ?_
    rw [← Equiv.sum_comp f]
    simp only [e, MeasurableEquiv.piCongrLeft_apply_apply]
  · intro _ _ _ p _ _ _ _ _ _ _ q _
    exact iInf₂_le_of_le _ (isCoupling_prod (Measure.pi p) q) (by simp)
  · -- The `some` coordinates form the old block and `none` is the new coordinate.
    intro I _ ih β _ _ p _ v φ hφ hlsc hv h q _
    let e := MeasurableEquiv.piOptionEquivProd β
    have hp := measurePreserving_piOptionEquivProd_symm p
    have hq := e.measurePreserving_symm q
    have hrec := ih (fun i => β (some i)) (P := fun i => p (some i)) (w := fun i => v (some i))
      (φ := fun i => φ (some i)) (fun i => hφ _) (fun i => hlsc _)
      (fun i => hv (some i)) (fun i => h (some i)) (q.map e).fst
    have hprod := iInf_add_comp_lintegral_prod_le (hφ none) (hlsc none) (hv none)
      (h none) (q.map e) (fun π => ∑ i, φ (some i) (∫⁻ z, v (some i) (z.1 i, z.2 i) ∂π)) hrec
    conv_rhs => rw [← hp.map_eq, ← hq.map_eq, Measure.klDiv_map_measurableEquiv]
    refine le_trans (le_iInf₂ fun γ hγ => ?_) hprod
    refine (iInf_lintegral_map_le hγ hp hq (w := fun i z => v i (z.1 i, z.2 i))
      (fun i => (hv i).comp (by fun_prop)) fun a => ∑ i, φ i (a i)).trans_eq ?_
    rw [Fintype.sum_option, add_comm]
    simp only [e, MeasurableEquiv.piOptionEquivProd_symm_apply_some,
      MeasurableEquiv.piOptionEquivProd_symm_apply_none]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := measurable_pi_apply (X := fun j => β (some j)) i
    rw [lintegral_map _ (measurable_fst.prodMap measurable_fst)]
    · simp only [Prod.map_fst, Prod.map_snd]
    · exact (hv (some i)).comp (hi.prodMap hi)

end MeasureTheory

end
