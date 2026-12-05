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

/-!
# The optimal transport cost between two measures

For a cost `c : α → β → ℝ≥0∞`, the transport cost between measures `μ` on `α` and `ν` on `β` is the
infimum of `∫⁻ c dπ` over all couplings `π`, that is, over all measures on `α × β` with marginals
`μ` and `ν`. For the distance of a metric space this is the Monge–Kantorovich (Wasserstein-1)
distance; the file does not show that it is a metric, but proves the properties used in
Talagrand's Chapter 6 (the order parameter of the diluted SK model).

## Main declarations

* `MeasureTheory.transportCost`: the infimum over couplings.
* `MeasureTheory.transportCost_le_lintegral`: any pair of random variables with laws `μ` and `ν`
  bounds the cost.
* `MeasureTheory.transportCost_swap`: symmetry.
* `MeasureTheory.enorm_integral_sub_le_transportCost`: Lipschitz test functions valued in a
  normed space; `MeasureTheory.ofReal_abs_integral_sub_le_transportCost` is the real case.
* `MeasureTheory.eq_of_transportCost_edist_eq_zero`: zero cost forces equal measures.
* `MeasureTheory.transportCost_edist_triangle`: the triangle inequality, by gluing two couplings
  along the middle measure (`map_compProd_prodMkLeft_snd`).
* `MeasureTheory.transportCost_pi_le`: tensorization, for probability measures and an additive cost
  on a finite product.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Eq. (A.66) and Section 6.3.
* [C. Villani, *Optimal Transport, Old and New*, 2009], Chapter 6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- The **optimal transport cost** between `μ` and `ν` for a cost function `c`: the infimum of
`∫⁻ c` over all couplings, that is over all measures on `α × β` with marginals `μ` and `ν`. -/
noncomputable def transportCost (c : α → β → ℝ≥0∞) (μ : Measure α) (ν : Measure β) : ℝ≥0∞ :=
  ⨅ (π : Measure (α × β)) (_ : π.fst = μ ∧ π.snd = ν), ∫⁻ p, c p.1 p.2 ∂π

theorem transportCost_le {c : α → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β}
    {π : Measure (α × β)} (h₁ : π.fst = μ) (h₂ : π.snd = ν) :
    transportCost c μ ν ≤ ∫⁻ p, c p.1 p.2 ∂π :=
  iInf₂_le π ⟨h₁, h₂⟩

/-- Any pair of random variables with laws `μ` and `ν` bounds the transport cost. -/
theorem transportCost_le_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : α → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} {X : Ω → α} {Y : Ω → β}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hc : Measurable (Function.uncurry c)) :
    transportCost c μ ν ≤ ∫⁻ ω, c (X ω) (Y ω) ∂P := by
  have hXY : AEMeasurable (fun ω => (X ω, Y ω)) P := hX.aemeasurable.prodMk hY.aemeasurable
  refine (transportCost_le (π := P.map fun ω => (X ω, Y ω)) ?_ ?_).trans_eq ?_
  · rw [Measure.fst_map_prodMk₀ hX.aemeasurable hY.aemeasurable]; exact hX.map_eq
  · rw [Measure.snd_map_prodMk₀ hX.aemeasurable hY.aemeasurable]; exact hY.map_eq
  · exact lintegral_map' hc.aemeasurable hXY

theorem transportCost_le_swap (c : α → β → ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    transportCost c μ ν ≤ transportCost (fun b a => c a b) ν μ := by
  refine le_iInf₂ fun π hπ => ?_
  refine (transportCost_le (π := π.map Prod.swap) ?_ ?_).trans_eq ?_
  · rw [Measure.fst_map_swap]; exact hπ.2
  · rw [Measure.snd_map_swap]; exact hπ.1
  · exact lintegral_map_equiv (fun p : α × β => c p.1 p.2) MeasurableEquiv.prodComm

/-- The transport cost is symmetric: exchanging the two measures exchanges the arguments of the
cost. -/
theorem transportCost_swap (c : α → β → ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    transportCost (fun b a => c a b) ν μ = transportCost c μ ν :=
  le_antisymm (transportCost_le_swap _ ν μ) (transportCost_le_swap c μ ν)

section Lipschitz

variable [PseudoEMetricSpace α] {μ ν : Measure α}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lipschitz test functions against a coupling.** For a `K`-Lipschitz `g` valued in a real
normed space, integrable against `μ` and `ν`, and a coupling `π` of `μ` and `ν`,
`‖∫ g dμ - ∫ g dν‖ₑ ≤ K ∫ d(x, y) dπ`. -/
theorem enorm_integral_sub_le_of_coupling {g : α → E} {K : NNReal} (hg : LipschitzWith K g)
    (hμ : Integrable g μ) (hν : Integrable g ν) {π : Measure (α × α)} (h₁ : π.fst = μ)
    (h₂ : π.snd = ν) :
    ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖ₑ ≤ K * ∫⁻ p, edist p.1 p.2 ∂π := by
  subst h₁ h₂
  have i₁ : Integrable (fun p : α × α => g p.1) π := hμ.comp_measurable measurable_fst
  have i₂ : Integrable (fun p : α × α => g p.2) π := hν.comp_measurable measurable_snd
  rw [Measure.fst, Measure.snd, integral_map measurable_fst.aemeasurable hμ.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hν.aestronglyMeasurable, ← integral_sub i₁ i₂,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun p => ?_)
  rw [← edist_eq_enorm_sub]
  exact hg p.1 p.2

/-- **Lipschitz test functions against a coupling.** For a `K`-Lipschitz `g` integrable against
`μ` and `ν`, and a coupling `π` of `μ` and `ν`, `|∫ g dμ - ∫ g dν| ≤ K ∫ d(x, y) dπ`. The real
case of `enorm_integral_sub_le_of_coupling`. -/
theorem ofReal_abs_integral_sub_le_of_coupling {g : α → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    (hμ : Integrable g μ) (hν : Integrable g ν) {π : Measure (α × α)} (h₁ : π.fst = μ)
    (h₂ : π.snd = ν) :
    ENNReal.ofReal |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ K * ∫⁻ p, edist p.1 p.2 ∂π := by
  rw [← Real.enorm_eq_ofReal_abs]
  exact enorm_integral_sub_le_of_coupling hg hμ hν h₁ h₂

/-- **Lipschitz test functions.** For a `K`-Lipschitz `g` with `K ≠ 0`, valued in a real normed
space and integrable against `μ` and `ν`, `‖∫ g dμ - ∫ g dν‖ₑ` is at most `K` times the transport
cost for the distance. (For `K = 0` the statement fails when `μ` and `ν` have different masses,
as there is no coupling.) -/
theorem enorm_integral_sub_le_transportCost {g : α → E} {K : NNReal} (hK : K ≠ 0)
    (hg : LipschitzWith K g) (hμ : Integrable g μ) (hν : Integrable g ν) :
    ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖ₑ ≤ K * transportCost (fun x y => edist x y) μ ν := by
  have h0 : (K : ℝ≥0∞) ≠ 0 := by simpa using hK
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.coe_ne_top)]
  refine le_iInf₂ fun π hπ => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.coe_ne_top), mul_comm]
  exact enorm_integral_sub_le_of_coupling hg hμ hν hπ.1 hπ.2

/-- **Lipschitz test functions.** For a `K`-Lipschitz `g` with `K ≠ 0`, integrable against `μ`
and `ν`, `|∫ g dμ - ∫ g dν|` is at most `K` times the transport cost for the distance. (For
`K = 0` the statement fails when `μ` and `ν` have different masses, as there is no coupling.) The
real case of `enorm_integral_sub_le_transportCost`. -/
theorem ofReal_abs_integral_sub_le_transportCost {g : α → ℝ} {K : NNReal} (hK : K ≠ 0)
    (hg : LipschitzWith K g) (hμ : Integrable g μ) (hν : Integrable g ν) :
    ENNReal.ofReal |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ K * transportCost (fun x y => edist x y) μ ν := by
  rw [← Real.enorm_eq_ofReal_abs]
  exact enorm_integral_sub_le_transportCost hK hg hμ hν

/-- **Zero transport cost forces equality.** Two finite Borel measures on a pseudo-emetric space
at transport cost zero for the distance are equal: they agree on the thickened indicators of every
closed set, which are Lipschitz, and these decrease to the indicator of the set. -/
theorem eq_of_transportCost_edist_eq_zero [BorelSpace α] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : transportCost (fun x y => edist x y) μ ν = 0) : μ = ν := by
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
    rw [h, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at key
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
  rw [BorelSpace.measurable_eq (α := α), borel_eq_generateFrom_isClosed]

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

variable [PseudoEMetricSpace α] [BorelSpace α] [SecondCountableTopology α]
  [StandardBorelSpace α] [Nonempty α]

/-- **Triangle inequality for the transport cost** on a second-countable standard Borel
pseudo-emetric space. Two couplings `μ ~ ν` and `ν ~ ρ` are glued along `ν` by disintegrating the
second one; the composite is a coupling of `μ` and `ρ`. -/
theorem transportCost_edist_triangle (μ ν ρ : Measure α) [IsFiniteMeasure ν] :
    transportCost (fun x y => edist x y) μ ρ ≤
      transportCost (fun x y => edist x y) μ ν + transportCost (fun x y => edist x y) ν ρ := by
  have aux : ∀ (π₁ : {π : Measure (α × α) // π.fst = μ ∧ π.snd = ν})
      (π₂ : {π : Measure (α × α) // π.fst = ν ∧ π.snd = ρ}),
      transportCost (fun x y => edist x y) μ ρ ≤
        ∫⁻ p, edist p.1 p.2 ∂π₁.1 + ∫⁻ p, edist p.1 p.2 ∂π₂.1 := by
    rintro ⟨π₁, h₁⟩ ⟨π₂, h₂⟩
    have : IsFiniteMeasure π₂ := by
      constructor; rw [← Measure.fst_univ, h₂.1]; exact measure_lt_top _ _
    have : IsFiniteMeasure π₁ := by
      constructor; rw [← Measure.snd_univ, h₁.2]; exact measure_lt_top _ _
    set Γ := π₁ ⊗ₘ Kernel.prodMkLeft α π₂.condKernel
    have hd : Measurable fun p : α × α => edist p.1 p.2 := measurable_edist
    have hΓ : Γ.map (fun p => (p.1.2, p.2)) = π₂ := by
      rw [map_compProd_prodMkLeft_snd, h₁.2, ← h₂.1]; exact π₂.disintegrate _
    have hΓ₁ : Γ.map Prod.fst = π₁ := Measure.fst_compProd _ _
    refine (transportCost_le (π := Γ.map fun p => (p.1.1, p.2)) ?_ ?_).trans ?_
    · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
      change Γ.map (Prod.fst ∘ Prod.fst) = μ
      rw [← Measure.map_map measurable_fst measurable_fst, hΓ₁]; exact h₁.1
    · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop), ← h₂.2, ← hΓ, Measure.snd,
        Measure.map_map measurable_snd (by fun_prop)]
      rfl
    · rw [lintegral_map hd (by fun_prop)]
      calc ∫⁻ p, edist p.1.1 p.2 ∂Γ
          ≤ ∫⁻ p, edist p.1.1 p.1.2 + edist p.1.2 p.2 ∂Γ :=
            lintegral_mono fun p => edist_triangle _ _ _
        _ = ∫⁻ p, edist p.1.1 p.1.2 ∂Γ + ∫⁻ p, edist p.1.2 p.2 ∂Γ :=
            lintegral_add_left (hd.comp (by fun_prop)) _
        _ = ∫⁻ p, edist p.1 p.2 ∂π₁ + ∫⁻ p, edist p.1 p.2 ∂π₂ := by
            rw [← hΓ₁, ← hΓ, lintegral_map hd measurable_fst, lintegral_map hd (by fun_prop)]
  refine (ENNReal.le_iInf_add_iInf aux).trans_eq ?_
  simp only [transportCost, iInf_subtype']

end Gluing

section Tensorization

variable {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, MeasurableSpace (β i)]

/-- **Product coupling.** Couplings `π i` of `μ i` and `ν i` give a coupling of the product
measures, under which the cost `∑ i, c i (x i) (y i)` integrates to `∑ i, ∫⁻ c i dπ i`. -/
theorem transportCost_pi_le_sum_lintegral (c : ∀ i, α i → β i → ℝ≥0∞)
    (hc : ∀ i, Measurable (Function.uncurry (c i))) (μ : ∀ i, Measure (α i))
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)] (π : ∀ i, Measure (α i × β i))
    (h₁ : ∀ i, (π i).fst = μ i) (h₂ : ∀ i, (π i).snd = ν i) :
    transportCost (fun x y => ∑ i, c i (x i) (y i)) (Measure.pi μ) (Measure.pi ν) ≤
      ∑ i, ∫⁻ p, c i p.1 p.2 ∂π i := by
  have hprob : ∀ i, IsProbabilityMeasure (π i) := fun i =>
    ⟨by rw [← Measure.fst_univ, h₁ i]; exact measure_univ⟩
  have hfst : ∀ i, IsProbabilityMeasure ((π i).map Prod.fst) := fun i => by
    change IsProbabilityMeasure (π i).fst; rw [h₁ i]; infer_instance
  have hsnd : ∀ i, IsProbabilityMeasure ((π i).map Prod.snd) := fun i =>
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  set split : (∀ i, α i × β i) → (∀ i, α i) × (∀ i, β i) := fun p => (fun i => (p i).1,
    fun i => (p i).2)
  have hsplit : Measurable split := by fun_prop
  refine (transportCost_le (π := (Measure.pi π).map split) ?_ ?_).trans_eq ?_
  · rw [Measure.fst, Measure.map_map measurable_fst hsplit]
    change (Measure.pi π).map (fun p i => (p i).1) = _
    rw [Measure.pi_map_pi (fun i => measurable_fst.aemeasurable)]
    exact congrArg Measure.pi (funext h₁)
  · rw [Measure.snd, Measure.map_map measurable_snd hsplit]
    change (Measure.pi π).map (fun p i => (p i).2) = _
    rw [Measure.pi_map_pi (fun i => measurable_snd.aemeasurable)]
    exact congrArg Measure.pi (funext h₂)
  · have hm : Measurable fun p : (∀ i, α i) × (∀ i, β i) => ∑ i, c i (p.1 i) (p.2 i) :=
      Finset.measurable_sum _ fun i _ => (hc i).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    rw [lintegral_map hm hsplit]
    simp only [split]
    rw [lintegral_finsetSum (f := fun i (a : ∀ i, α i × β i) => c i (a i).1 (a i).2) _
      fun i _ => (hc i).comp (measurable_pi_apply i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (measurePreserving_eval (μ := π) i).lintegral_comp (hc i)

/-- **Tensorization of the transport cost.** For probability measures and the additive cost
`∑ i, c i (x i) (y i)` on a finite product, the transport cost between the product measures is at
most the sum of the transport costs between the factors (Talagrand, (6.68)). -/
theorem transportCost_pi_le (c : ∀ i, α i → β i → ℝ≥0∞)
    (hc : ∀ i, Measurable (Function.uncurry (c i))) (μ : ∀ i, Measure (α i))
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    transportCost (fun x y => ∑ i, c i (x i) (y i)) (Measure.pi μ) (Measure.pi ν) ≤
      ∑ i, transportCost (c i) (μ i) (ν i) := by
  let C := fun i => {π : Measure (α i × β i) // π.fst = μ i ∧ π.snd = ν i}
  have hC : ∀ i, Nonempty (C i) := fun i => ⟨⟨(μ i).prod (ν i), Measure.fst_prod,
    Measure.snd_prod⟩⟩
  have hsum : ∑ i, transportCost (c i) (μ i) (ν i) =
      ⨅ π : ∀ i, C i, ∑ i, ∫⁻ p, c i p.1 p.2 ∂(π i).1 := by
    rw [ENNReal.iInf_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [transportCost, iInf_subtype']
      exact ((Function.surjective_eval i).iInf_comp
        (fun π : C i => ∫⁻ p, c i p.1 p.2 ∂π.1)).symm
    · intro t π π'
      classical
      refine ⟨fun i => if ∫⁻ p, c i p.1 p.2 ∂(π i).1 ≤ ∫⁻ p, c i p.1 p.2 ∂(π' i).1 then π i
        else π' i, fun i _ => ?_⟩
      dsimp only
      split_ifs with h
      · exact ⟨le_rfl, h⟩
      · exact ⟨(not_le.1 h).le, le_rfl⟩
  rw [hsum]
  exact le_iInf fun π => transportCost_pi_le_sum_lintegral c hc μ ν (fun i => (π i).1)
    (fun i => (π i).2.1) (fun i => (π i).2.2)

end Tensorization

end MeasureTheory
