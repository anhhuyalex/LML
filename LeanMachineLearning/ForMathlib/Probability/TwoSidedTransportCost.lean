/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.WeakTransportCost
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.Posterior
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Kernel

/-!
# Two-sided weak transport costs

A coupling of `μ` and `ν` has two disintegrations: a kernel `κ` from the first point to the second
one, and a kernel `κ'` in the other direction. The *two-sided weak transport cost* charges a cost
for each of the two conditional laws, and takes the infimum over the couplings:
`twoSidedTransportCost C D μ ν = inf ∫⁻ x, C x (κ x) ∂μ + ∫⁻ y, D y (κ' y) ∂ν`.
With one of the two costs equal to `0` this is the weak transport cost in one direction. In general
it is larger than the sum of the two weak transport costs, because one coupling has to serve both
directions.

## Main results

* `ProbabilityTheory.twoSidedTransportCost`: the two-sided transport cost.
* `ProbabilityTheory.twoSidedTransportCost_zero_right` and
  `ProbabilityTheory.twoSidedTransportCost_zero_left`: the weak transport cost as a special case.
* `ProbabilityTheory.twoSidedTransportCost_map_le`: invariance under measurable equivalences.
* `ProbabilityTheory.exists_kernel_twoSidedTransportCost_le`: measurable selection of almost optimal
  couplings.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 8.2.
* P.-M. Samson, *Concentration of measure inequalities for Markov chains and Φ-mixing processes*,
  Ann. Probab. 28 (2000).
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace ProbabilityTheory

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X']
  [MeasurableSpace Y']

/-- The **two-sided weak transport cost** between `μ` and `ν`: the infimum over the couplings of
the sum of a cost `C x ρ` of the conditional law `ρ` of the second point given the first point `x`
and a cost `D y ρ` of the conditional law `ρ` of the first point given the second point `y`. The
coupling is given by its two disintegrations `κ` and `κ'`. -/
noncomputable def twoSidedTransportCost (C : X → Measure Y → ℝ≥0∞) (D : Y → Measure X → ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (κ : Kernel X Y) (κ' : Kernel Y X) (_ : IsMarkovKernel κ) (_ : IsMarkovKernel κ')
    (_ : ν ⊗ₘ κ' = (μ ⊗ₘ κ).map Prod.swap), ∫⁻ x, C x (κ x) ∂μ + ∫⁻ y, D y (κ' y) ∂ν

/-- The two-sided transport cost as an infimum over the two disintegrations of a coupling. -/
theorem twoSidedTransportCost_def (C : X → Measure Y → ℝ≥0∞) (D : Y → Measure X → ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) :
    twoSidedTransportCost C D μ ν = ⨅ (κ : Kernel X Y) (κ' : Kernel Y X) (_ : IsMarkovKernel κ)
      (_ : IsMarkovKernel κ') (_ : ν ⊗ₘ κ' = (μ ⊗ₘ κ).map Prod.swap),
      ∫⁻ x, C x (κ x) ∂μ + ∫⁻ y, D y (κ' y) ∂ν :=
  (rfl)

/-- The two disintegrations of a coupling bound the two-sided transport cost. -/
theorem twoSidedTransportCost_le {C : X → Measure Y → ℝ≥0∞} {D : Y → Measure X → ℝ≥0∞}
    {μ : Measure X} {ν : Measure Y} (κ : Kernel X Y) (κ' : Kernel Y X) [hκ : IsMarkovKernel κ]
    [hκ' : IsMarkovKernel κ'] (h : ν ⊗ₘ κ' = (μ ⊗ₘ κ).map Prod.swap) :
    twoSidedTransportCost C D μ ν ≤ ∫⁻ x, C x (κ x) ∂μ + ∫⁻ y, D y (κ' y) ∂ν :=
  iInf₂_le_of_le κ κ' (iInf₂_le_of_le hκ hκ' (iInf_le _ h))

/-- A two-sided transport cost below `b` is realized by a coupling of cost below `b`. -/
theorem twoSidedTransportCost_lt_iff {C : X → Measure Y → ℝ≥0∞} {D : Y → Measure X → ℝ≥0∞}
    {μ : Measure X} {ν : Measure Y} {b : ℝ≥0∞} : twoSidedTransportCost C D μ ν < b ↔
      ∃ (κ : Kernel X Y) (κ' : Kernel Y X), IsMarkovKernel κ ∧ IsMarkovKernel κ' ∧
        ν ⊗ₘ κ' = (μ ⊗ₘ κ).map Prod.swap ∧ ∫⁻ x, C x (κ x) ∂μ + ∫⁻ y, D y (κ' y) ∂ν < b := by
  simp only [twoSidedTransportCost, iInf_lt_iff, exists_prop]

/-- Two kernels are the disintegrations of one coupling if and only if the iterated integrals
agree. -/
theorem compProd_eq_map_swap_iff {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {κ : Kernel X Y} {κ' : Kernel Y X} [IsSFiniteKernel κ] [IsSFiniteKernel κ'] :
    ν ⊗ₘ κ' = (μ ⊗ₘ κ).map Prod.swap ↔ ∀ f : X × Y → ℝ≥0∞, Measurable f →
      ∫⁻ x, ∫⁻ y, f (x, y) ∂κ x ∂μ = ∫⁻ y, ∫⁻ x, f (x, y) ∂κ' y ∂ν := by
  constructor
  · intro h f hf
    have h1 := congrArg (fun m => ∫⁻ q, f q.swap ∂m) h
    have hf' : Measurable fun q : Y × X => f q.swap := hf.comp measurable_swap
    rw [lintegral_map hf' measurable_swap, Measure.lintegral_compProd hf'] at h1
    simp only [Prod.swap_swap, Prod.swap_prod_mk] at h1
    rw [h1, Measure.lintegral_compProd hf]
  · intro h
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hf' : Measurable fun q : X × Y => f q.swap := hf.comp measurable_swap
    rw [lintegral_map hf measurable_swap, Measure.lintegral_compProd hf,
      Measure.lintegral_compProd hf']
    exact (h _ hf').symm

/-- The disintegration in one direction sends one marginal to the other one. -/
theorem comp_eq_of_compProd_eq_map_swap {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {κ : Kernel X Y} {κ' : Kernel Y X} [IsSFiniteKernel κ] [IsMarkovKernel κ']
    (h : ν ⊗ₘ κ' = (μ ⊗ₘ κ).map Prod.swap) : κ ∘ₘ μ = ν := by
  rw [← Measure.snd_compProd, ← Measure.fst_map_swap, ← h, Measure.fst_compProd]

private lemma twoSidedTransportCost_swap_le (C : X → Measure Y → ℝ≥0∞) (D : Y → Measure X → ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) :
    twoSidedTransportCost D C ν μ ≤ twoSidedTransportCost C D μ ν := by
  refine le_iInf₂ fun κ κ' => le_iInf₂ fun hκ hκ' => le_iInf fun h => ?_
  rw [add_comm]
  refine twoSidedTransportCost_le κ' κ ?_
  rw [h, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]

/-- Exchanging the two marginals. -/
theorem twoSidedTransportCost_comm (C : X → Measure Y → ℝ≥0∞) (D : Y → Measure X → ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) :
    twoSidedTransportCost C D μ ν = twoSidedTransportCost D C ν μ :=
  le_antisymm (twoSidedTransportCost_swap_le D C ν μ) (twoSidedTransportCost_swap_le C D μ ν)

/-- Without a cost for the second conditional law, the two-sided cost is the weak transport cost. -/
theorem twoSidedTransportCost_zero_right [StandardBorelSpace X] (C : X → Measure Y → ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [SFinite ν] :
    twoSidedTransportCost C (fun _ _ => 0) μ ν = weakTransportCost C μ ν := by
  have := nonempty_of_isProbabilityMeasure μ
  rw [weakTransportCost_def]
  refine le_antisymm (le_iInf₂ fun κ hκ => le_iInf fun h => ?_)
    (le_iInf₂ fun κ κ' => le_iInf₂ fun hκ hκ' => le_iInf fun h => ?_)
  · refine (twoSidedTransportCost_le κ (κ†μ) ?_).trans (by simp)
    rw [← compProd_posterior_eq_map_swap, h]
  · rw [lintegral_zero, add_zero]
    exact iInf₂_le_of_le κ hκ (iInf_le _ (comp_eq_of_compProd_eq_map_swap h))

/-- Without a cost for the first conditional law, the two-sided cost is the weak transport cost in
the other direction. -/
theorem twoSidedTransportCost_zero_left [StandardBorelSpace Y] (D : Y → Measure X → ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [IsProbabilityMeasure ν] :
    twoSidedTransportCost (fun _ _ => 0) D μ ν = weakTransportCost D ν μ := by
  rw [twoSidedTransportCost_comm, twoSidedTransportCost_zero_right]

/-- The two-sided cost is at least the sum of the weak transport costs in both directions, which may
be attained by different couplings. -/
theorem weakTransportCost_add_le_twoSidedTransportCost (C : X → Measure Y → ℝ≥0∞)
    (D : Y → Measure X → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] :
    weakTransportCost C μ ν + weakTransportCost D ν μ ≤ twoSidedTransportCost C D μ ν := by
  refine le_iInf₂ fun κ κ' => le_iInf₂ fun hκ hκ' => le_iInf fun h => ?_
  refine add_le_add (weakTransportCost_le κ (comp_eq_of_compProd_eq_map_swap h))
    (weakTransportCost_le κ' (comp_eq_of_compProd_eq_map_swap (κ' := κ) ?_))
  rw [h, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]

/-- Two-sided transport costs along measurable equivalences. -/
theorem twoSidedTransportCost_map_le (C : X' → Measure Y' → ℝ≥0∞) (D : Y' → Measure X' → ℝ≥0∞)
    (e : X ≃ᵐ X') (f : Y ≃ᵐ Y') (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] :
    twoSidedTransportCost C D (μ.map e) (ν.map f) ≤
      twoSidedTransportCost (fun x ρ => C (e x) (ρ.map f)) (fun y ρ => D (f y) (ρ.map e)) μ ν := by
  refine le_iInf₂ fun κ κ' => le_iInf₂ fun hκ hκ' => le_iInf fun h => ?_
  have h1 : IsMarkovKernel (κ.map f) := Kernel.IsMarkovKernel.map _ f.measurable
  have h2 : IsMarkovKernel (κ'.map e) := Kernel.IsMarkovKernel.map _ e.measurable
  refine (twoSidedTransportCost_le ((κ.map f).comap e.symm e.symm.measurable)
    ((κ'.map e).comap f.symm f.symm.measurable) ?_).trans_eq ?_
  · refine compProd_eq_map_swap_iff.2 fun g hg => ?_
    simp only [lintegral_map_equiv, Kernel.comap_apply, MeasurableEquiv.symm_apply_apply,
      Kernel.map_apply _ e.measurable, Kernel.map_apply _ f.measurable]
    exact compProd_eq_map_swap_iff.1 h (fun q => g (e q.1, f q.2)) (by fun_prop)
  · simp only [lintegral_map_equiv, Kernel.comap_apply, MeasurableEquiv.symm_apply_apply,
      Kernel.map_apply _ e.measurable, Kernel.map_apply _ f.measurable]

section Selection

variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
  [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Y] [Nonempty Z]

omit [Nonempty Y] in
/-- The weak cost of a coupling, as a function of the coupling, through the conditional kernel of
the identity kernel on couplings. -/
private lemma measurable_lintegral_condKernel_val {W : Type*} [MeasurableSpace W]
    {C : Y → Measure Z → ℝ≥0∞}
    (hC : Measurable fun q : Y × ProbabilityMeasure Z => C q.1 q.2.toMeasure)
    (K : Kernel W (Y × Z)) [IsMarkovKernel K] :
    Measurable fun p => ∫⁻ y, C y (K.condKernel (p, y)) ∂(K.fst p) :=
  Measurable.lintegral_kernel_prod_right' (κ := K.fst)
    (f := fun q : W × Y => C q.2 (K.condKernel q))
    (measurable_cost_kernel hC measurable_snd K.condKernel)

omit [StandardBorelSpace Y] [Nonempty Y] in
/-- The conditional kernel of a kernel computes the cost of every disintegration. -/
private lemma lintegral_condKernel_eq {W : Type*} [MeasurableSpace W] {C : Y → Measure Z → ℝ≥0∞}
    (K : Kernel W (Y × Z)) [IsMarkovKernel K] [MeasurableSpace.CountableOrCountablyGenerated W Y]
    {w : W} {μ : Measure Y} [SFinite μ] {η : Kernel Y Z}
    [IsMarkovKernel η] (h : K w = μ ⊗ₘ η) :
    ∫⁻ y, C y (K.condKernel (w, y)) ∂(K.fst w) = ∫⁻ y, C y (η y) ∂μ := by
  have hfst : (K w).fst = μ := by rw [h, Measure.fst_compProd]
  have hK : K.fst w = μ := (Kernel.fst_apply K w).trans hfst
  have h1 := Kernel.condKernel_apply_eq_condKernel K w
  have h2 := eq_condKernel_of_measure_eq_compProd (ρ := K w) η (by rw [hfst, h])
  rw [hK] at h1 ⊢
  rw [hfst] at h2
  refine lintegral_congr_ae ?_
  filter_upwards [h1, h2] with y hy1 hy2
  rw [hy1, hy2]

omit [StandardBorelSpace Y] [Nonempty Y] in
/-- The conditional kernel of a kernel disintegrates each of its values. -/
private lemma eq_compProd_condKernel_sectR (K : Kernel A (Y × Z)) [IsMarkovKernel K]
    [MeasurableSpace.CountableOrCountablyGenerated A Y] (a : A) :
    (K a).fst ⊗ₘ K.condKernel.sectR a = K a := by
  conv_rhs => rw [← (K a).disintegrate (K a).condKernel]
  have hae := Kernel.condKernel_apply_eq_condKernel K a
  rw [Kernel.fst_apply] at hae
  exact Measure.compProd_congr hae

/-- Measurable selection of almost optimal couplings: if the two-sided transport cost between
`κ₁ a` and `κ₂ a` is at most `b a` for every `a`, then one pair of kernels on the products does this
for almost every `a`, up to an additive error. -/
theorem exists_kernel_twoSidedTransportCost_le {C : Y → Measure Z → ℝ≥0∞}
    {D : Z → Measure Y → ℝ≥0∞}
    (hC : Measurable fun q : Y × ProbabilityMeasure Z => C q.1 q.2.toMeasure)
    (hD : Measurable fun q : Z × ProbabilityMeasure Y => D q.1 q.2.toMeasure)
    (κ₁ : Kernel A Y) (κ₂ : Kernel A Z)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {ρ : Measure A} [SFinite ρ] {b : A → ℝ≥0∞}
    (hb : Measurable b) (h : ∀ a, twoSidedTransportCost C D (κ₁ a) (κ₂ a) ≤ b a) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ (η : Kernel (A × Y) Z) (η' : Kernel (A × Z) Y), IsMarkovKernel η ∧ IsMarkovKernel η' ∧
      ∀ᵐ a ∂ρ, κ₂ a ⊗ₘ η'.sectR a = (κ₁ a ⊗ₘ η.sectR a).map Prod.swap ∧
        ∫⁻ y, C y (η (a, y)) ∂κ₁ a + ∫⁻ z, D z (η' (a, z)) ∂κ₂ a ≤ b a + ε := by
  let K : Kernel (ProbabilityMeasure (Y × Z)) (Y × Z) :=
    ⟨fun p => p.toMeasure, measurable_subtypeVal⟩
  have hK : IsMarkovKernel K := ⟨fun p => inferInstanceAs (IsProbabilityMeasure p.toMeasure)⟩
  let J := fun p => ∫⁻ y, C y (K.condKernel (p, y)) ∂(K.fst p) +
    ∫⁻ z, D z (K.swapRight.condKernel (p, z)) ∂(K.swapRight.fst p)
  have hJ (p : ProbabilityMeasure (Y × Z)) (μ : Measure Y) (ν : Measure Z) [SFinite μ] [SFinite ν]
      (η : Kernel Y Z) (η' : Kernel Z Y) [IsMarkovKernel η] [IsMarkovKernel η']
      (h1 : p.toMeasure = μ ⊗ₘ η) (h2 : p.toMeasure.map Prod.swap = ν ⊗ₘ η') :
      J p = ∫⁻ y, C y (η y) ∂μ + ∫⁻ z, D z (η' z) ∂ν :=
    congrArg₂ (· + ·) (lintegral_condKernel_eq K h1)
      (lintegral_condKernel_eq K.swapRight ((Kernel.swapRight_apply _ _).trans h2))
  let R := fun a (π : Measure (Y × Z)) => ∃ p : ProbabilityMeasure (Y × Z),
    p.toMeasure = π ∧ J p ≤ b a + ε
  have hR : MeasurableSet {q : A × ProbabilityMeasure (Y × Z) | R q.1 q.2.toMeasure} := by
    have : {q : A × ProbabilityMeasure (Y × Z) | R q.1 q.2.toMeasure} =
        {q | J q.2 ≤ b q.1 + ε} := by
      ext q
      refine ⟨fun ⟨p, hp, hle⟩ => ?_, fun hle => ⟨q.2, rfl, hle⟩⟩
      rwa [show p = q.2 from Subtype.ext hp] at hle
    rw [this]
    exact measurableSet_le (((measurable_lintegral_condKernel_val hC K).add
      (measurable_lintegral_condKernel_val hD K.swapRight)).comp measurable_snd)
      ((hb.comp measurable_fst).add measurable_const)
  obtain ⟨ξ, hξ, hsel⟩ := κ₁.exists_ae_isCoupling_and κ₂ (μ := ρ) hR (.of_forall fun a => by
    rcases eq_or_ne (b a) ∞ with htop | htop
    · exact ⟨_, TauCeti.isCoupling_prod (κ₁ a) (κ₂ a), ⟨(κ₁ a).prod (κ₂ a), inferInstance⟩, rfl,
        by simp [htop]⟩
    obtain ⟨η, η', hη, hη', hswap, hlt⟩ := twoSidedTransportCost_lt_iff.1
      ((h a).trans_lt (ENNReal.lt_add_right htop hε.ne'))
    refine ⟨κ₁ a ⊗ₘ η, ⟨Measure.fst_compProd _ _, (Measure.snd_compProd _ _).trans
      (comp_eq_of_compProd_eq_map_swap hswap)⟩, ⟨κ₁ a ⊗ₘ η, inferInstance⟩, rfl, ?_⟩
    exact (hJ ⟨κ₁ a ⊗ₘ η, inferInstance⟩ _ _ η η' rfl hswap.symm).trans_le hlt.le)
  refine ⟨ξ.condKernel, ξ.swapRight.condKernel, inferInstance, inferInstance,
    hsel.mono fun a ⟨hπ, p, hp, hcost⟩ => ?_⟩
  have h1 := eq_compProd_condKernel_sectR ξ a
  have h2 := eq_compProd_condKernel_sectR ξ.swapRight a
  rw [hπ.fst_eq] at h1
  rw [Kernel.swapRight_apply, Measure.fst_map_swap, hπ.snd_eq] at h2
  exact ⟨by rw [h1, h2], (hJ p _ _ _ (ξ.swapRight.condKernel.sectR a)
    (hp.trans h1.symm) (by rw [hp, h2])).symm.trans_le hcost⟩

end Selection

end ProbabilityTheory

end
