/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture

/-!
# The optimal transport cost between two measures

For a cost `c : α × β → ℝ≥0∞`, Tau Ceti's `TauCeti.transportCost c μ ν` is the infimum of `∫⁻ c dπ`
over the couplings `π` of `μ` and `ν` (`TauCeti.IsCoupling`). Tau Ceti proves its basic properties:
the bound by any coupling (`TauCeti.transportCost_le_lintegral`), monotonicity, symmetry
(`TauCeti.transportCost_comp_swap`, `TauCeti.transportCost_comm`) and subadditivity
(`TauCeti.transportCost_finset_sum_le`). This file adds the properties used in Talagrand's
Chapter 6 (the order parameter of the diluted SK model).

## Main declarations

* `MeasureTheory.lintegral_diagonalCoupling_eq_zero`: Tau Ceti's diagonal coupling costs nothing
  for a cost vanishing on the diagonal.
* `MeasureTheory.transportCost_le_lintegral_of_hasLaw_of_hasLaw`: any pair of random variables
  with laws `μ` and `ν` bounds the cost.
* `MeasureTheory.transportCost_map_le`: pushing couplings forward along measurable maps.
* `MeasureTheory.integral_sub_integral_eq_of_coupling`: a difference of integrals as one integral
  against a coupling.
* `MeasureTheory.enorm_integral_sub_le_transportCost`: Lipschitz test functions valued in a
  normed space; `MeasureTheory.ofReal_abs_integral_sub_le_transportCost` is the real case.
* `MeasureTheory.tendsto_integral_of_tendsto_transportCost`: vanishing transport cost gives
  convergence of the integrals of Lipschitz functions.
* `MeasureTheory.eq_of_transportCost_edist_eq_zero`: zero cost forces equal measures.
* `MeasureTheory.transportCost_le_add`: the triangle inequality for a general cost, by gluing two
  couplings along the middle measure (`map_compProd_prodMkLeft_snd`);
  `MeasureTheory.transportCost_edist_triangle` is the case of a metric and
  `MeasureTheory.transportCost_sum_edist_triangle` that of the `ℓ¹` cost on a finite product.
* `MeasureTheory.transportCost_pi_le`: tensorization, for probability measures and an additive cost
  on a finite product.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Eq. (A.66) and Section 6.3.
* [C. Villani, *Optimal Transport, Old and New*, 2009], Chapter 6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal

namespace MeasureTheory

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- The diagonal coupling `μ.diagonalCoupling` (the law of `(x, x)` for `x ∼ μ`) has zero cost for
every cost vanishing on the diagonal. -/
theorem lintegral_diagonalCoupling_eq_zero {c : α × α → ℝ≥0∞} (hc : ∀ x, c (x, x) = 0)
    (μ : Measure α) : ∫⁻ z, c z ∂μ.diagonalCoupling = 0 := by
  rw [← (Measure.measurePreserving_diagonal μ).map_eq]
  exact nonpos_iff_eq_zero.1 ((lintegral_map_le _
    (measurable_id.prodMk measurable_id).aemeasurable).trans_eq (by simp [hc]))

/-- A coupling is concentrated on the product of the sets supporting its marginals. -/
theorem Measure.prod_set_eq_one_of_fst_snd {π : Measure (α × β)} [IsProbabilityMeasure π]
    {C : Set α} {D : Set β} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h₁ : π.fst C = 1) (h₂ : π.snd D = 1) : π (C ×ˢ D) = 1 := by
  have ha : ∀ᵐ p ∂π, p.1 ∈ C := ae_of_ae_map measurable_fst.aemeasurable
    ((prob_compl_eq_zero_iff hC).2 h₁ |> ae_iff.2)
  have hb : ∀ᵐ p ∂π, p.2 ∈ D := ae_of_ae_map measurable_snd.aemeasurable
    ((prob_compl_eq_zero_iff hD).2 h₂ |> ae_iff.2)
  exact (prob_compl_eq_zero_iff (hC.prod hD)).1 (ae_iff.1 (ha.and hb))

/-- Any pair of random variables with laws `μ` and `ν` bounds the transport cost. -/
theorem transportCost_le_lintegral_of_hasLaw_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : α × β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} {X : Ω → α} {Y : Ω → β}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hc : Measurable c) :
    transportCost c μ ν ≤ ∫⁻ ω, c (X ω, Y ω) ∂P :=
  (transportCost_le_lintegral (isCoupling_map_prodMk_of_aemeasurable hX.aemeasurable
    hY.aemeasurable hX.map_eq hY.map_eq) c).trans_eq
    (lintegral_map' hc.aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable))

/-- **Pushing couplings forward.** The transport cost between the images of `μ` and `ν` under
measurable maps `f` and `g` is at most the transport cost between `μ` and `ν` for the pulled-back
cost `c (f x, g y)`. -/
theorem transportCost_map_le {α' β' : Type*} [MeasurableSpace α'] [MeasurableSpace β']
    {f : α → α'} {g : β → β'} (hf : Measurable f) (hg : Measurable g) {c : α' × β' → ℝ≥0∞}
    (hc : Measurable c) (μ : Measure α) (ν : Measure β) :
    transportCost c (μ.map f) (ν.map g) ≤ transportCost (fun z : α × β => c (f z.1, g z.2)) μ ν :=
  le_transportCost fun π hπ => transportCost_le_lintegral_of_hasLaw_of_hasLaw (P := π)
    (X := fun p => f p.1) (Y := fun p => g p.2)
    ⟨by fun_prop, by rw [← hπ.fst_eq, Measure.fst, Measure.map_map hf measurable_fst]; rfl⟩
    ⟨by fun_prop, by rw [← hπ.snd_eq, Measure.snd, Measure.map_map hg measurable_snd]; rfl⟩ hc

/-- The difference of the integrals of `f` and `g` against the marginals of a coupling is the
integral of `f x - g y` against the coupling. -/
theorem integral_sub_integral_eq_of_coupling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {f : α → E} {g : β → E} (hf : Integrable f μ)
    (hg : Integrable g ν) {π : Measure (α × β)} (hπ : IsCoupling π μ ν) :
    ∫ x, f x ∂μ - ∫ y, g y ∂ν = ∫ p, (f p.1 - g p.2) ∂π := by
  obtain ⟨h₁, h₂⟩ := hπ
  subst h₁ h₂
  have hfst : ∫ x, f x ∂π.fst = ∫ p, f p.1 ∂π :=
    integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable
  have hsnd : ∫ y, g y ∂π.snd = ∫ p, g p.2 ∂π :=
    integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable
  rw [hfst, hsnd]
  exact (integral_sub (hf.comp_measurable measurable_fst) (hg.comp_measurable measurable_snd)).symm

section Lipschitz

variable [PseudoEMetricSpace α] {μ ν : Measure α}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lipschitz test functions against a coupling.** For a `K`-Lipschitz `g` valued in a real
normed space, integrable against `μ` and `ν`, and a coupling `π` of `μ` and `ν`,
`‖∫ g dμ - ∫ g dν‖ₑ ≤ K ∫ d(x, y) dπ`. -/
theorem enorm_integral_sub_le_of_coupling {g : α → E} {K : NNReal} (hg : LipschitzWith K g)
    (hμ : Integrable g μ) (hν : Integrable g ν) {π : Measure (α × α)} (hπ : IsCoupling π μ ν) :
    ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖ₑ ≤ K * ∫⁻ p, edist p.1 p.2 ∂π := by
  rw [integral_sub_integral_eq_of_coupling hμ hν hπ, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun p => ?_)
  rw [← eDist_eq_eNorm_sub]
  exact hg p.1 p.2

/-- **Lipschitz test functions against a coupling.** For a `K`-Lipschitz `g` integrable against
`μ` and `ν`, and a coupling `π` of `μ` and `ν`, `|∫ g dμ - ∫ g dν| ≤ K ∫ d(x, y) dπ`. The real
case of `enorm_integral_sub_le_of_coupling`. -/
theorem ofReal_abs_integral_sub_le_of_coupling {g : α → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    (hμ : Integrable g μ) (hν : Integrable g ν) {π : Measure (α × α)} (hπ : IsCoupling π μ ν) :
    ENNReal.ofReal |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ K * ∫⁻ p, edist p.1 p.2 ∂π := by
  rw [← Real.eNorm_eq_ofReal_abs]
  exact enorm_integral_sub_le_of_coupling hg hμ hν hπ

/-- **Lipschitz test functions.** For a `K`-Lipschitz `g` with `K ≠ 0`, valued in a real normed
space and integrable against `μ` and `ν`, `‖∫ g dμ - ∫ g dν‖ₑ` is at most `K` times the transport
cost for the distance. (For `K = 0` the statement fails when `μ` and `ν` have different masses,
as there is no coupling.) -/
theorem enorm_integral_sub_le_transportCost {g : α → E} {K : NNReal} (hK : K ≠ 0)
    (hg : LipschitzWith K g) (hμ : Integrable g μ) (hν : Integrable g ν) :
    ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖ₑ ≤ K * transportCost (fun z => edist z.1 z.2) μ ν := by
  have h0 : (K : ℝ≥0∞) ≠ 0 := by simpa using hK
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.coe_ne_top)]
  refine le_transportCost fun π hπ => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.coe_ne_top), mul_comm]
  exact enorm_integral_sub_le_of_coupling hg hμ hν hπ

/-- **Lipschitz test functions.** For a `K`-Lipschitz `g` with `K ≠ 0`, integrable against `μ`
and `ν`, `|∫ g dμ - ∫ g dν|` is at most `K` times the transport cost for the distance. (For
`K = 0` the statement fails when `μ` and `ν` have different masses, as there is no coupling.) The
real case of `enorm_integral_sub_le_transportCost`. -/
theorem ofReal_abs_integral_sub_le_transportCost {g : α → ℝ} {K : NNReal} (hK : K ≠ 0)
    (hg : LipschitzWith K g) (hμ : Integrable g μ) (hν : Integrable g ν) :
    ENNReal.ofReal |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤
      K * transportCost (fun z => edist z.1 z.2) μ ν := by
  rw [← Real.eNorm_eq_ofReal_abs]
  exact enorm_integral_sub_le_transportCost hK hg hμ hν

/-- **Vanishing transport cost gives convergence on Lipschitz functions.** -/
theorem tendsto_integral_of_tendsto_transportCost {ι : Type*} {l : Filter ι} {μs : ι → Measure α}
    (h : Filter.Tendsto (fun i => transportCost (fun z => edist z.1 z.2) (μs i) ν) l (nhds 0))
    {g : α → E} {K : NNReal} (hg : LipschitzWith K g) (hμ : ∀ i, Integrable g (μs i))
    (hν : Integrable g ν) :
    Filter.Tendsto (fun i => ∫ x, g x ∂μs i) l (nhds (∫ x, g x ∂ν)) := by
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (g := fun _ => 0) (h := fun i => ((K + 1 : NNReal) : ℝ≥0∞) *
      transportCost (fun z => edist z.1 z.2) (μs i) ν) ?_ (fun _ => zero_le) fun i => ?_)
  · simpa using ENNReal.Tendsto.const_mul (a := ((K + 1 : NNReal) : ℝ≥0∞)) h
      (Or.inr ENNReal.coe_ne_top)
  · rw [eDist_eq_eNorm_sub]
    exact enorm_integral_sub_le_transportCost (by simp) (hg.weaken le_self_add) (hμ i) hν

/-- **Zero transport cost forces equality.** Two finite Borel measures on a pseudo-emetric space
at transport cost zero for the distance are equal: they agree on the thickened indicators of every
closed set, which are Lipschitz, and these decrease to the indicator of the set. -/
theorem eq_of_transportCost_edist_eq_zero [BorelSpace α] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : transportCost (fun z => edist z.1 z.2) μ ν = 0) : μ = ν := by
  have hlip (δ : ℝ) (hδ : 0 < δ) (F : Set α) :
      ∫⁻ x, thickenedIndicator hδ F x ∂μ = ∫⁻ x, thickenedIndicator hδ F x ∂ν := by
    let g : α → ℝ := fun x => (thickenedIndicator hδ F x : ℝ)
    have hg : LipschitzWith δ.toNNReal⁻¹ g := fun x y =>
      lipschitzWith_thickenedIndicator hδ F x y
    have hK : δ.toNNReal⁻¹ ≠ 0 := inv_ne_zero (by simpa using hδ)
    have hgm : Continuous g := NNReal.continuous_coe.comp (thickenedIndicator hδ F).continuous
    have hbd : ∀ x, ‖g x‖ ≤ 1 := fun x => by
      simpa [g, Real.norm_eq_abs] using thickenedIndicator_le_one hδ F x
    have hμi : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ hbd)
    have hνi : Integrable g ν := Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ hbd)
    have key := ofReal_abs_integral_sub_le_transportCost hK hg hμi hνi
    simp only [h, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff,
      sub_eq_zero] at key
    rw [lintegral_coe_eq_integral _ hμi, lintegral_coe_eq_integral _ hνi]
    exact congrArg ENNReal.ofReal key
  have hclosed : ∀ F : Set α, IsClosed F → μ F = ν F := fun F hF => by
    have lim := fun (ρ : Measure α) [IsFiniteMeasure ρ] => measure_of_cont_bdd_of_tendsto_indicator
      ρ hF.measurableSet (fun n => thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) F)
      (fun n x => thickenedIndicator_le_one _ F x) (by
        have t := thickenedIndicator_tendsto_indicator_closure
          (fun n => Nat.one_div_pos_of_nat (n := n)) tendsto_one_div_add_atTop_nhds_zero_nat F
        rwa [hF.closure_eq] at t)
    have hμ := lim μ
    simp_rw [hlip] at hμ
    exact tendsto_nhds_unique hμ (lim ν)
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun F hF => hclosed F hF)
    (hclosed _ isClosed_univ)
  rw [BorelSpace.measurable_eq (X := α), borel_eq_generateFrom_isClosed]

end Lipschitz

section Gluing

open ProbabilityTheory.Kernel in
/-- Integrating a function of the last two coordinates against `π ⊗ₘ (κ ∘ snd)` is integrating
against `π.snd ⊗ₘ κ`. -/
theorem lintegral_compProd_prodMkLeft_snd (π : Measure (α × β)) [SFinite π] (κ : Kernel β γ)
    [IsSFiniteKernel κ] {f : β × γ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f (p.1.2, p.2) ∂(π ⊗ₘ prodMkLeft α κ) = ∫⁻ q, f q ∂(π.snd ⊗ₘ κ) := by
  rw [Measure.lintegral_compProd (f := fun p : (α × β) × γ => f (p.1.2, p.2))
    (hf.comp (by fun_prop)), Measure.lintegral_compProd hf, Measure.snd,
    lintegral_map _ measurable_snd]
  · rfl
  · exact hf.lintegral_kernel_prod_right'

open ProbabilityTheory.Kernel in
/-- **Gluing along the middle coordinate.** The image of `π ⊗ₘ (κ ∘ snd)` under the projection to
the last two coordinates is `π.snd ⊗ₘ κ`. -/
theorem map_compProd_prodMkLeft_snd (π : Measure (α × β)) [SFinite π] (κ : Kernel β γ)
    [IsSFiniteKernel κ] :
    (π ⊗ₘ prodMkLeft α κ).map (fun p => (p.1.2, p.2)) = π.snd ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, ← lintegral_indicator_one hs,
    ← lintegral_compProd_prodMkLeft_snd π κ (f := s.indicator 1) (measurable_one.indicator hs),
    ← lintegral_indicator_one (hs.preimage (by fun_prop))]
  rfl

/-- **Triangle inequality for the transport cost, general costs.** If
`c₃ (x, z) ≤ c₁ (x, y) + c₂ (y, z)` for all `x y z`, then the transport cost for `c₃` between `μ`
and `ρ` is at most the cost for `c₁` between `μ` and `ν` plus the cost for `c₂` between `ν` and
`ρ`, `ν` being finite. Two couplings `μ ~ ν` and `ν ~ ρ` are glued along `ν` by disintegrating the
second one (`ρ` lives on a standard Borel space); the composite is a coupling of `μ` and `ρ`. -/
theorem transportCost_le_add [StandardBorelSpace γ] [Nonempty γ] {c₁ : α × β → ℝ≥0∞}
    {c₂ : β × γ → ℝ≥0∞} {c₃ : α × γ → ℝ≥0∞} (h₁ : Measurable c₁) (h₂ : Measurable c₂)
    (h₃ : Measurable c₃) (h : ∀ x y z, c₃ (x, z) ≤ c₁ (x, y) + c₂ (y, z)) (μ : Measure α)
    (ν : Measure β) (ρ : Measure γ) [IsFiniteMeasure ν] :
    transportCost c₃ μ ρ ≤ transportCost c₁ μ ν + transportCost c₂ ν ρ := by
  have aux : ∀ (π₁ : {π : Measure (α × β) // IsCoupling π μ ν})
      (π₂ : {π : Measure (β × γ) // IsCoupling π ν ρ}),
      transportCost c₃ μ ρ ≤ ∫⁻ p, c₁ p ∂π₁.val + ∫⁻ p, c₂ p ∂π₂.val := by
    rintro ⟨π₁, h₁'⟩ ⟨π₂, h₂'⟩
    have : IsFiniteMeasure π₂ := by
      constructor; rw [← Measure.fst_univ, h₂'.fst_eq]; exact measure_lt_top _ _
    have : IsFiniteMeasure π₁ := by
      constructor; rw [← Measure.snd_univ, h₁'.snd_eq]; exact measure_lt_top _ _
    set Γ := π₁ ⊗ₘ Kernel.prodMkLeft α π₂.condKernel
    have hΓ : Γ.map (fun p => (p.1.2, p.2)) = π₂ := by
      rw [map_compProd_prodMkLeft_snd, h₁'.snd_eq, ← h₂'.fst_eq]; exact π₂.disintegrate _
    have hΓ₁ : Γ.map Prod.fst = π₁ := Measure.fst_compProd _ _
    refine (transportCost_le_lintegral (π := Γ.map fun p => (p.1.1, p.2)) ⟨?_, ?_⟩ c₃).trans ?_
    · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop), ← h₁'.fst_eq, ← hΓ₁]
      exact (Measure.map_map measurable_fst measurable_fst).symm
    · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop), ← h₂'.snd_eq, ← hΓ,
        Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
      rfl
    · rw [lintegral_map h₃ (by fun_prop)]
      calc ∫⁻ p, c₃ (p.1.1, p.2) ∂Γ
          ≤ ∫⁻ p, c₁ p.1 + c₂ (p.1.2, p.2) ∂Γ :=
            lintegral_mono fun p => h p.1.1 p.1.2 p.2
        _ = ∫⁻ p, c₁ p.1 ∂Γ + ∫⁻ p, c₂ (p.1.2, p.2) ∂Γ :=
            lintegral_add_left (h₁.comp measurable_fst) _
        _ = ∫⁻ p, c₁ p ∂π₁ + ∫⁻ p, c₂ p ∂π₂ := by
            rw [← hΓ₁, ← hΓ, lintegral_map h₁ measurable_fst, lintegral_map h₂ (by fun_prop)]
  refine (ENNReal.le_iInf_add_iInf aux).trans_eq ?_
  simp only [transportCost_def, iInf_subtype']

variable [PseudoEMetricSpace α] [BorelSpace α] [SecondCountableTopology α]
  [StandardBorelSpace α] [Nonempty α]

/-- **Triangle inequality for the transport cost** on a second-countable standard Borel
pseudo-emetric space: the case `c₁ = c₂ = c₃ = edist` of `transportCost_le_add`. -/
theorem transportCost_edist_triangle (μ ν ρ : Measure α) [IsFiniteMeasure ν] :
    transportCost (fun z => edist z.1 z.2) μ ρ ≤
      transportCost (fun z => edist z.1 z.2) μ ν + transportCost (fun z => edist z.1 z.2) ν ρ :=
  transportCost_le_add measurable_edist measurable_edist measurable_edist
    (fun _ _ _ => edist_triangle _ _ _) μ ν ρ

end Gluing

section Tensorization

variable {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, MeasurableSpace (β i)]

/-- **Existence of the product coupling.** Couplings `π i` of `μ i` and `ν i` give a coupling
`Γ` of the product measures, under which the cost `∑ i, c i (x i, y i)` integrates to
`∑ i, ∫⁻ c i dπ i`. -/
theorem exists_pi_coupling (c : ∀ i, α i × β i → ℝ≥0∞) (hc : ∀ i, Measurable (c i))
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)]
    (π : ∀ i, Measure (α i × β i)) (hπ : ∀ i, IsCoupling (π i) (μ i) (ν i)) :
    ∃ Γ : Measure ((∀ i, α i) × (∀ i, β i)), IsCoupling Γ (Measure.pi μ) (Measure.pi ν) ∧
      ∫⁻ p, ∑ i, c i (p.1 i, p.2 i) ∂Γ = ∑ i, ∫⁻ p, c i p ∂π i := by
  have hprob : ∀ i, IsProbabilityMeasure (π i) := fun i =>
    ⟨by rw [← Measure.fst_univ, (hπ i).fst_eq]; exact measure_univ⟩
  set split : (∀ i, α i × β i) → (∀ i, α i) × (∀ i, β i) := fun p => (fun i => (p i).1,
    fun i => (p i).2)
  have hsplit : Measurable split := by fun_prop
  refine ⟨(Measure.pi π).map split, ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hsplit]
    exact (Measure.pi_map_pi fun i => measurable_fst.aemeasurable).trans
      (congrArg Measure.pi (funext fun i => (hπ i).fst_eq))
  · rw [Measure.snd, Measure.map_map measurable_snd hsplit]
    exact (Measure.pi_map_pi fun i => measurable_snd.aemeasurable).trans
      (congrArg Measure.pi (funext fun i => (hπ i).snd_eq))
  · have hm : Measurable fun p : (∀ i, α i) × (∀ i, β i) => ∑ i, c i (p.1 i, p.2 i) :=
      Finset.measurable_sum _ fun i _ => (hc i).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    rw [lintegral_map hm hsplit]
    simp only [split, Prod.mk.eta]
    rw [lintegral_finsetSum (f := fun i (a : ∀ i, α i × β i) => c i (a i)) _
      fun i _ => (hc i).comp (measurable_pi_apply i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (measurePreserving_eval (μ := π) i).lintegral_comp (hc i)

/-- **Sum of transport costs as one infimum.** If each pair `μ i`, `ν i` has a coupling, the sum
over `i` of the transport costs is the infimum, over families of couplings `π i`, of the sums of
the costs: the infima are taken coordinatewise because a pointwise minimum of two families is a
family. -/
theorem sum_transportCost_eq_iInf (c : ∀ i, α i × β i → ℝ≥0∞) (μ : ∀ i, Measure (α i))
    (ν : ∀ i, Measure (β i)) (h : ∀ i, ∃ π : Measure (α i × β i), IsCoupling π (μ i) (ν i)) :
    ∑ i, transportCost (c i) (μ i) (ν i) =
      ⨅ π : ∀ i, {π : Measure (α i × β i) // IsCoupling π (μ i) (ν i)},
        ∑ i, ∫⁻ p, c i p ∂(π i).val := by
  have hC : ∀ i, Nonempty {π : Measure (α i × β i) // IsCoupling π (μ i) (ν i)} :=
    fun i => (h i).elim fun π hπ => ⟨⟨π, hπ⟩⟩
  rw [ENNReal.iInf_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [transportCost_def, iInf_subtype']
    exact ((Function.surjective_eval (β := fun i =>
      {π : Measure (α i × β i) // IsCoupling π (μ i) (ν i)}) i).iInf_comp
      (fun π : {π : Measure (α i × β i) // IsCoupling π (μ i) (ν i)} =>
        ∫⁻ p, c i p ∂π.val)).symm
  · intro t π π'
    refine ⟨fun i => if ∫⁻ p, c i p ∂(π i).val ≤ ∫⁻ p, c i p ∂(π' i).val then π i
      else π' i, fun i _ => ?_⟩
    dsimp only
    split_ifs with h
    · exact ⟨le_rfl, h⟩
    · exact ⟨(not_le.1 h).le, le_rfl⟩

/-- **Tensorization of the transport cost.** For probability measures and the additive cost
`∑ i, c i (x i, y i)` on a finite product, the transport cost between the product measures is at
most the sum of the transport costs between the factors (Talagrand, (6.68)). -/
theorem transportCost_pi_le (c : ∀ i, α i × β i → ℝ≥0∞) (hc : ∀ i, Measurable (c i))
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    transportCost (fun z : (∀ i, α i) × (∀ i, β i) => ∑ i, c i (z.1 i, z.2 i))
        (Measure.pi μ) (Measure.pi ν) ≤
      ∑ i, transportCost (c i) (μ i) (ν i) := by
  rw [sum_transportCost_eq_iInf c μ ν fun i => ⟨_, isCoupling_prod (μ i) (ν i)⟩]
  refine le_iInf fun π => ?_
  obtain ⟨Γ, hΓ, hΓc⟩ := exists_pi_coupling c hc μ ν (fun i => (π i).val) fun i => (π i).property
  exact (transportCost_le_lintegral hΓ _).trans_eq hΓc

/-- **Triangle inequality for the `ℓ¹` transport cost** on a finite product: for the cost
`∑ i, edist (x i) (y i)` (Talagrand (6.68)) on `ι → α`, with `α` a second-countable standard Borel
pseudo-emetric space. This is `transportCost_le_add` for the cost `∑ i, edist`. -/
theorem transportCost_sum_edist_triangle {α : Type*} [MeasurableSpace α] [PseudoEMetricSpace α]
    [BorelSpace α] [SecondCountableTopology α] [StandardBorelSpace α] [Nonempty α]
    (μ ν ρ : Measure (ι → α)) [IsFiniteMeasure ν] :
    transportCost (fun z : (ι → α) × (ι → α) => ∑ i, edist (z.1 i) (z.2 i)) μ ρ ≤
      transportCost (fun z : (ι → α) × (ι → α) => ∑ i, edist (z.1 i) (z.2 i)) μ ν +
        transportCost (fun z : (ι → α) × (ι → α) => ∑ i, edist (z.1 i) (z.2 i)) ν ρ := by
  have hm : Measurable fun z : (ι → α) × (ι → α) => ∑ i, edist (z.1 i) (z.2 i) :=
    Finset.measurable_sum _ fun i _ => measurable_edist.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  exact transportCost_le_add hm hm hm
    (fun x y z => (Finset.sum_le_sum fun i _ => edist_triangle (x i) (y i) (z i)).trans_eq
      (Finset.sum_add_distrib)) μ ν ρ

end Tensorization

end MeasureTheory
