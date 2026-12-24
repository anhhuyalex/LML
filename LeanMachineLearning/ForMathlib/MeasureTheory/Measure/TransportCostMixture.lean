/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostContraction
import TauCeti.MeasureTheory.Measure.Restrict.Partition

/-!
# Transport cost of a parameter-dependent image: the mixture coupling

Let `P` be a finite measure on parameters `ϑ`, and `F ϑ : X → γ` maps depending measurably on `ϑ`.
For two probability measures `ν`, `μ` on `X` the laws of `F ϑ x` under `P ⊗ ν` and `P ⊗ μ` are at
transport cost at most the `P`-average of what the Lipschitz-type bound on `F ϑ` costs: if
`c (F ϑ x, F ϑ y) ≤ G ϑ x y + B ϑ` and the average of `G ϑ x y` over the parameters in the fibre
`{J = s}` of a finite-valued `J` is at most `P {J = s} * d s (x, y)`, then the cost is at most
`∫ D (J ϑ) dP + ∫ B dP`, where `D s` bounds the transport cost for `d s` between `ν` and `μ`.

The coupling is the mixture over the finitely many values `s` of `J` of the products
`P|_{J = s} ⊗ π_s` with near-optimal couplings `π_s` of `ν` and `μ` for the cost `d s`: no
measurable selection of couplings is needed, and `F ϑ` need not factor through a marginal.
For a Lipschitz bound in the `ℓ¹` distance with weights this is Talagrand's Proposition 6.4.4.

## Main declarations

* `MeasureTheory.transportCost_map_prod_le_mul_add`: one fibre.
* `MeasureTheory.transportCost_map_prod_le_lintegral_add`: the mixture over the values of `J`.
* `MeasureTheory.transportCost_map_prod_le_of_edist_weights`: the `ℓ¹` case with weights
  `w ϑ i` and `J ϑ` a finite set of coordinates.
* `MeasureTheory.transportCost_map_prod_le_of_prod_weights_off_set`: weights independent of the
  structure, with a bound for the cost instead of a Lipschitz bound on an exceptional set.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Proposition 6.4.4, the proof
  after (6.90).
-/

@[expose] public section

open TauCeti

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

variable {Θ X γ κ : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace γ]

/-- **One fibre of the mixture coupling.** Let `c (F ϑ x, F ϑ y) ≤ G ϑ x y + B ϑ`, and suppose the
`P`-average of `G ϑ x y` is at most `a * d (x, y)` (`a` finite). Then the transport cost between the
laws of `F ϑ x` under `P ⊗ ν` and `P ⊗ μ` is at most `a` times the transport cost for `d` between
`ν` and `μ`, plus the average of `B`. The coupling is `P ⊗ π` for couplings `π` of `ν` and `μ`. -/
theorem transportCost_map_prod_le_mul_add (P : Measure Θ) [IsFiniteMeasure P] {F : Θ → X → γ}
    (hF : Measurable (Function.uncurry F)) {c : γ × γ → ℝ≥0∞}
    (hc : Measurable c) {G : Θ → X → X → ℝ≥0∞}
    (hG : Measurable fun p : Θ × (X × X) => G p.1 p.2.1 p.2.2) {B : Θ → ℝ≥0∞}
    (hB : Measurable B) {C : Set X}
    (hFG : ∀ ϑ, ∀ x ∈ C, ∀ y ∈ C, c (F ϑ x, F ϑ y) ≤ G ϑ x y + B ϑ)
    {d : X × X → ℝ≥0∞} {a : ℝ≥0∞} (ha : a ≠ ⊤) (hGd : ∀ x y, ∫⁻ ϑ, G ϑ x y ∂P ≤ a * d (x, y))
    (ν μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνC : ∀ᵐ x ∂ν, x ∈ C) (hμC : ∀ᵐ y ∂μ, y ∈ C) :
    transportCost c ((P.prod ν).map (Function.uncurry F)) ((P.prod μ).map (Function.uncurry F)) ≤
      a * transportCost d ν μ + ∫⁻ ϑ, B ϑ ∂P := by
  have key : ∀ π : Measure (X × X), IsCoupling π ν μ →
      transportCost c ((P.prod ν).map (Function.uncurry F))
        ((P.prod μ).map (Function.uncurry F)) ≤ a * ∫⁻ p, d p ∂π + ∫⁻ ϑ, B ϑ ∂P := by
    rintro π ⟨h₁, h₂⟩
    have hπ : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, h₁]; exact measure_univ⟩
    set Φ : Θ × (X × X) → γ × γ := fun q => (F q.1 q.2.1, F q.1 q.2.2) with hΦ
    have hΦm : Measurable Φ :=
      (hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (hF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    refine (transportCost_le_lintegral (π := (P.prod π).map Φ) ⟨?_, ?_⟩ _).trans ?_
    · rw [Measure.fst, Measure.map_map measurable_fst hΦm]
      have : (Prod.fst ∘ Φ) = Function.uncurry F ∘ Prod.map id Prod.fst := rfl
      rw [this, ← Measure.map_map hF (by fun_prop),
        ← Measure.map_prod_map P π measurable_id measurable_fst, Measure.map_id]
      change Measure.map _ (P.prod π.fst) = _
      rw [h₁]
    · rw [Measure.snd, Measure.map_map measurable_snd hΦm]
      have : (Prod.snd ∘ Φ) = Function.uncurry F ∘ Prod.map id Prod.snd := rfl
      rw [this, ← Measure.map_map hF (by fun_prop),
        ← Measure.map_prod_map P π measurable_id measurable_snd, Measure.map_id]
      change Measure.map _ (P.prod π.snd) = _
      rw [h₂]
    · have hπC : ∀ᵐ p ∂π, p.1 ∈ C ∧ p.2 ∈ C := by
        have h1 : ∀ᵐ p ∂π, p.1 ∈ C :=
          ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (by
            change ∀ᵐ x ∂π.fst, x ∈ C
            rw [h₁]; exact hνC)
        have h2 : ∀ᵐ p ∂π, p.2 ∈ C :=
          ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (by
            change ∀ᵐ x ∂π.snd, x ∈ C
            rw [h₂]; exact hμC)
        filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, hp2⟩
      have hqC : ∀ᵐ q ∂P.prod π, q.2.1 ∈ C ∧ q.2.2 ∈ C :=
        (Measure.quasiMeasurePreserving_snd (μ := P) (ν := π)).ae hπC
      rw [lintegral_map hc hΦm]
      calc ∫⁻ q, c (Φ q) ∂P.prod π
          ≤ ∫⁻ q, (G q.1 q.2.1 q.2.2 + B q.1) ∂P.prod π :=
            lintegral_mono_ae (hqC.mono fun q hq => hFG _ _ hq.1 _ hq.2)
        _ = ∫⁻ q, G q.1 q.2.1 q.2.2 ∂P.prod π + ∫⁻ q, B q.1 ∂P.prod π :=
            lintegral_add_left hG _
        _ ≤ a * ∫⁻ p, d p ∂π + ∫⁻ ϑ, B ϑ ∂P := by
            gcongr
            · rw [lintegral_prod_symm _ hG.aemeasurable]
              calc ∫⁻ y, ∫⁻ ϑ, G ϑ y.1 y.2 ∂P ∂π ≤ ∫⁻ y, a * d y ∂π :=
                    lintegral_mono fun y => hGd y.1 y.2
                _ = a * ∫⁻ p, d p ∂π := lintegral_const_mul' _ _ ha
            · exact (measurePreserving_fst (μ := P) (ν := π)).lintegral_comp hB |>.le
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using key (ν.prod μ) (isCoupling_prod ν μ)
  · conv_rhs => rw [transportCost_def, ENNReal.mul_iInf_of_ne ha0 ha, ENNReal.iInf_add]
    refine le_iInf fun π => ?_
    rw [ENNReal.mul_iInf_of_ne ha0 ha, ENNReal.iInf_add]
    exact le_iInf fun hπ => key π hπ

section Mixture

variable [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- **The mixture coupling.** Let `J : Θ → κ` be a measurable map to a finite discrete space,
`c (F ϑ x, F ϑ y) ≤ G ϑ x y + B ϑ`, and suppose that for every value `s` of `J` the average of
`G ϑ x y` over the fibre `{J = s}` is at most `P {J = s} * d s (x, y)`. If `D s` bounds the
transport
cost for `d s` between `ν` and `μ`, then the transport cost between the laws of `F ϑ x` under
`P ⊗ ν` and `P ⊗ μ` is at most `∫ D (J ϑ) dP + ∫ B dP`. -/
theorem transportCost_map_prod_le_lintegral_add [Finite κ] (P : Measure Θ) [IsFiniteMeasure P]
    {J : Θ → κ} (hJ : Measurable J) {F : Θ → X → γ} (hF : Measurable (Function.uncurry F))
    {c : γ × γ → ℝ≥0∞} (hc : Measurable c) {G : Θ → X → X → ℝ≥0∞}
    (hG : Measurable fun p : Θ × (X × X) => G p.1 p.2.1 p.2.2) {B : Θ → ℝ≥0∞}
    (hB : Measurable B) {C : Set X}
    (hFG : ∀ ϑ, ∀ x ∈ C, ∀ y ∈ C, c (F ϑ x, F ϑ y) ≤ G ϑ x y + B ϑ)
    {d : κ → X × X → ℝ≥0∞} {D : κ → ℝ≥0∞}
    (hGd : ∀ s x y, ∫⁻ ϑ in J ⁻¹' {s}, G ϑ x y ∂P ≤ P (J ⁻¹' {s}) * d s (x, y))
    (ν μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνC : ∀ᵐ x ∂ν, x ∈ C) (hμC : ∀ᵐ y ∂μ, y ∈ C)
    (hD : ∀ s, transportCost (d s) ν μ ≤ D s) :
    transportCost c ((P.prod ν).map (Function.uncurry F)) ((P.prod μ).map (Function.uncurry F)) ≤
      ∫⁻ ϑ, D (J ϑ) ∂P + ∫⁻ ϑ, B ϑ ∂P := by
  have := Fintype.ofFinite κ
  have hsplit : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], (P.prod ρ).map (Function.uncurry F) =
      ∑ s, ((P.restrict (J ⁻¹' {s})).prod ρ).map (Function.uncurry F) := by
    intro ρ _
    conv_lhs => rw [← Measure.sum_restrict_preimage_singleton P hJ]
    rw [Measure.prod_sum_left, Measure.map_sum hF.aemeasurable,
      Measure.sum_fintype]
  rw [hsplit ν, hsplit μ]
  refine (transportCost_finset_sum_le Finset.univ _ _ _).trans ?_
  have hfib : ∀ s, transportCost c (((P.restrict (J ⁻¹' {s})).prod ν).map (Function.uncurry F))
      (((P.restrict (J ⁻¹' {s})).prod μ).map (Function.uncurry F)) ≤
      P (J ⁻¹' {s}) * D s + ∫⁻ ϑ in J ⁻¹' {s}, B ϑ ∂P := fun s =>
    (transportCost_map_prod_le_mul_add (P.restrict (J ⁻¹' {s})) hF hc hG hB hFG
      (measure_ne_top P _) (hGd s) ν μ hνC hμC).trans (by gcongr; exact hD s)
  refine (Finset.sum_le_sum fun s _ => hfib s).trans ?_
  rw [Finset.sum_add_distrib]
  have hm : ∀ s, MeasurableSet (J ⁻¹' {s}) := fun s => hJ (measurableSet_singleton s)
  refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
  · conv_rhs => rw [← Measure.sum_restrict_preimage_singleton P hJ]
    rw [Measure.sum_fintype, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [setLIntegral_congr_fun (hm s) (g := fun _ => D s) (fun ϑ hϑ => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hϑ; rw [hϑ]),
      setLIntegral_const, mul_comm]
  · conv_rhs => rw [← Measure.sum_restrict_preimage_singleton P hJ]
    rw [Measure.sum_fintype, lintegral_finsetSum_measure]

/-- **The mixture coupling for the `ℓ¹` distance with weights (Talagrand's Proposition 6.4.4).**
Let `J ϑ` be a finite set of coordinates, finite-valued and measurable in `ϑ`, and
`c (F ϑ x, F ϑ y) ≤ ∑_{i ∈ J ϑ} w ϑ i * edist (x i) (y i) + B ϑ` for measurable weights `w`.
Suppose that on each fibre `{J = s}` and for `i ∈ s` the weight `w ϑ i` has average at most `W`
(that is, `∫_{J = s} w · i dP ≤ P {J = s} * W`, `W` finite). If `D s` bounds the `ℓ¹` transport
cost on the coordinates in `s` between `ν` and `μ`, then the laws of `F ϑ x` under `P ⊗ ν` and
`P ⊗ μ` are at transport cost at most `W ∫ D (J ϑ) dP + ∫ B dP`. -/
theorem transportCost_map_prod_le_of_edist_weights {ι α : Type*} [Finite ι] [MeasurableSpace α]
    [PseudoEMetricSpace α] [BorelSpace α] [SecondCountableTopology α]
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)] (P : Measure Θ)
    [IsFiniteMeasure P] {J : Θ → Finset ι} (hJ : Measurable J) {F : Θ → (ι → α) → γ}
    (hF : Measurable (Function.uncurry F)) {c : γ × γ → ℝ≥0∞}
    (hc : Measurable c) {w : Θ → ι → ℝ≥0∞} (hw : ∀ i, Measurable fun ϑ => w ϑ i)
    {B : Θ → ℝ≥0∞} (hB : Measurable B) {W : ℝ≥0∞} (hW : W ≠ ⊤) {C : Set (ι → α)}
    (hFG : ∀ ϑ, ∀ x ∈ C, ∀ y ∈ C,
      c (F ϑ x, F ϑ y) ≤ ∑ i ∈ J ϑ, w ϑ i * edist (x i) (y i) + B ϑ)
    (hwJ : ∀ s, ∀ i ∈ s, ∫⁻ ϑ in J ⁻¹' {s}, w ϑ i ∂P ≤ P (J ⁻¹' {s}) * W)
    (ν μ : Measure (ι → α)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνC : ∀ᵐ x ∂ν, x ∈ C) (hμC : ∀ᵐ y ∂μ, y ∈ C) {D : Finset ι → ℝ≥0∞}
    (hD : ∀ s, transportCost (fun z : (ι → α) × (ι → α) => ∑ i ∈ s, edist (z.1 i) (z.2 i)) ν μ ≤
      D s) :
    transportCost c ((P.prod ν).map (Function.uncurry F)) ((P.prod μ).map (Function.uncurry F)) ≤
      W * ∫⁻ ϑ, D (J ϑ) ∂P + ∫⁻ ϑ, B ϑ ∂P := by
  have := Fintype.ofFinite ι
  have hm : ∀ i, Measurable fun p : Θ × ((ι → α) × (ι → α)) =>
      w p.1 i * edist (p.2.1 i) (p.2.2 i) := fun i =>
    ((hw i).comp measurable_fst).mul (measurable_edist.comp
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  have hG : Measurable fun p : Θ × ((ι → α) × (ι → α)) =>
      ∑ i ∈ J p.1, w p.1 i * edist (p.2.1 i) (p.2.2 i) := by
    have : (fun p : Θ × ((ι → α) × (ι → α)) => ∑ i ∈ J p.1, w p.1 i * edist (p.2.1 i) (p.2.2 i)) =
        fun p => ∑ i, ({p : Θ × ((ι → α) × (ι → α)) | i ∈ J p.1}).indicator
          (fun p => w p.1 i * edist (p.2.1 i) (p.2.2 i)) p := by
      funext p
      classical
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [this]
    exact Finset.measurable_sum _ fun i _ => (hm i).indicator
      ((hJ.comp measurable_fst) (Set.toFinite {s : Finset ι | i ∈ s}).measurableSet)
  refine (transportCost_map_prod_le_lintegral_add P hJ hF hc hG hB hFG (d := fun s z =>
    W * ∑ i ∈ s, edist (z.1 i) (z.2 i)) (D := fun s => W * D s) (fun s x y => ?_) ν μ hνC hμC
    (fun s => ?_)).trans_eq ?_
  · calc ∫⁻ ϑ in J ⁻¹' {s}, ∑ i ∈ J ϑ, w ϑ i * edist (x i) (y i) ∂P
        = ∫⁻ ϑ in J ⁻¹' {s}, ∑ i ∈ s, w ϑ i * edist (x i) (y i) ∂P :=
          setLIntegral_congr_fun (hJ (measurableSet_singleton s)) (fun ϑ hϑ => by
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at hϑ; rw [hϑ])
      _ = ∑ i ∈ s, (∫⁻ ϑ in J ⁻¹' {s}, w ϑ i ∂P) * edist (x i) (y i) := by
          rw [lintegral_finsetSum _ fun i _ => (hw i).mul_const _]
          exact Finset.sum_congr rfl fun i _ => lintegral_mul_const _ (hw i)
      _ ≤ ∑ i ∈ s, (P (J ⁻¹' {s}) * W) * edist (x i) (y i) :=
          Finset.sum_le_sum fun i hi => by gcongr; exact hwJ s i hi
      _ = P (J ⁻¹' {s}) * (W * ∑ i ∈ s, edist (x i) (y i)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  · refine (le_mul_transportCost_of_forall_coupling hW (fun π hπ => ?_)).trans
      (by gcongr; exact hD s)
    refine (transportCost_le_lintegral hπ _).trans_eq ?_
    exact lintegral_const_mul' _ _ hW
  · rw [lintegral_const_mul' _ _ hW]

/-- **The mixture coupling when the weights are independent of the structure, for laws concentrated
on a set `C`.** Let the
parameters be a pair `ϑ = (ϑ₁, ϑ₂)` with law `P₁ ⊗ P₂`, the set `J ϑ₁` of coordinates depend only on
`ϑ₁` (the structure) and the weights `w ϑ₁ ϑ₂ i` on both (the marks). If the average of `w ϑ₁ · i`
over the marks is at most `W` for every `ϑ₁` and `i ∈ J ϑ₁`, the hypothesis of
`transportCost_map_prod_le_of_edist_weights` holds: this is the step "using independence" of the
proof of Talagrand's Proposition 6.4.4, where `E_θ` of the weights `S_{j(i)} exp 2 S_{j(i)}` is
`E S exp 2 S`. The Lipschitz-type bound on `F` is only needed on a set `C` of arguments that carries
both laws (for instance the probability densities). -/
theorem transportCost_map_prod_le_of_prod_weights_of_ae_mem {Θ₁ Θ₂ ι α : Type*} [Finite ι]
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] [MeasurableSpace α] [PseudoEMetricSpace α]
    [BorelSpace α] [SecondCountableTopology α] [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)] (P₁ : Measure Θ₁) [IsFiniteMeasure P₁]
    (P₂ : Measure Θ₂) [IsProbabilityMeasure P₂] {J : Θ₁ → Finset ι} (hJ : Measurable J)
    {F : Θ₁ × Θ₂ → (ι → α) → γ} (hF : Measurable (Function.uncurry F))
    {c : γ × γ → ℝ≥0∞} (hc : Measurable c) {w : Θ₁ → Θ₂ → ι → ℝ≥0∞}
    (hw : ∀ i, Measurable fun p : Θ₁ × Θ₂ => w p.1 p.2 i) {B : Θ₁ × Θ₂ → ℝ≥0∞}
    (hB : Measurable B) {W : ℝ≥0∞} (hW : W ≠ ⊤) {C : Set (ι → α)}
    (hFG : ∀ ϑ, ∀ x ∈ C, ∀ y ∈ C,
      c (F ϑ x, F ϑ y) ≤ ∑ i ∈ J ϑ.1, w ϑ.1 ϑ.2 i * edist (x i) (y i) + B ϑ)
    (hwJ : ∀ ϑ₁, ∀ i ∈ J ϑ₁, ∫⁻ ϑ₂, w ϑ₁ ϑ₂ i ∂P₂ ≤ W)
    (ν μ : Measure (ι → α)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνC : ∀ᵐ x ∂ν, x ∈ C) (hμC : ∀ᵐ y ∂μ, y ∈ C) {D : Finset ι → ℝ≥0∞}
    (hD : ∀ s, transportCost (fun z : (ι → α) × (ι → α) => ∑ i ∈ s, edist (z.1 i) (z.2 i)) ν μ ≤
      D s) :
    transportCost c (((P₁.prod P₂).prod ν).map (Function.uncurry F))
        (((P₁.prod P₂).prod μ).map (Function.uncurry F)) ≤
      W * ∫⁻ ϑ₁, D (J ϑ₁) ∂P₁ + ∫⁻ ϑ, B ϑ ∂P₁.prod P₂ := by
  have hJ' : Measurable fun ϑ : Θ₁ × Θ₂ => J ϑ.1 := hJ.comp measurable_fst
  have hpre : ∀ s : Finset ι, (fun ϑ : Θ₁ × Θ₂ => J ϑ.1) ⁻¹' {s} = (J ⁻¹' {s}) ×ˢ Set.univ :=
    fun s => by ext; simp
  have hm : ∀ s : Finset ι, MeasurableSet (J ⁻¹' {s}) := fun s => hJ (measurableSet_singleton s)
  have h := transportCost_map_prod_le_of_edist_weights (P₁.prod P₂) hJ' hF hc hw hB hW hFG
    (fun s i hi => ?_) ν μ hνC hμC hD
  · have hDm : Measurable D := measurable_of_finite D
    have := (measurePreserving_fst (μ := P₁) (ν := P₂)).lintegral_comp (hDm.comp hJ)
    rw [show ∫⁻ ϑ : Θ₁ × Θ₂, D (J ϑ.1) ∂P₁.prod P₂ = ∫⁻ ϑ₁, D (J ϑ₁) ∂P₁ from this] at h
    exact h
  · rw [hpre, ← Measure.restrict_prod_eq_prod_univ, Measure.prod_prod, measure_univ, mul_one,
      lintegral_prod _ (hw i).aemeasurable]
    calc ∫⁻ ϑ₁ in J ⁻¹' {s}, ∫⁻ ϑ₂, w ϑ₁ ϑ₂ i ∂P₂ ∂P₁ ≤ ∫⁻ ϑ₁ in J ⁻¹' {s}, W ∂P₁ :=
          setLIntegral_mono' (hm s) fun ϑ₁ hϑ₁ => hwJ ϑ₁ i (by
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at hϑ₁; rw [hϑ₁]; exact hi)
      _ = P₁ (J ⁻¹' {s}) * W := by rw [setLIntegral_const]; ring


/-- **The mixture coupling when the weights are independent of the structure.** Let the
parameters be a pair `ϑ = (ϑ₁, ϑ₂)` with law `P₁ ⊗ P₂`, the set `J ϑ₁` of coordinates depend only on
`ϑ₁` (the structure) and the weights `w ϑ₁ ϑ₂ i` on both (the marks). If the average of `w ϑ₁ · i`
over the marks is at most `W` for every `ϑ₁` and `i ∈ J ϑ₁`, the hypothesis of
`transportCost_map_prod_le_of_edist_weights` holds: this is the step "using independence" of the
proof of Talagrand's Proposition 6.4.4, where `E_θ` of the weights `S_{j(i)} exp 2 S_{j(i)}` is
`E S exp 2 S`. -/
theorem transportCost_map_prod_le_of_prod_weights {Θ₁ Θ₂ ι α : Type*} [Finite ι]
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] [MeasurableSpace α] [PseudoEMetricSpace α]
    [BorelSpace α] [SecondCountableTopology α] [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)] (P₁ : Measure Θ₁) [IsFiniteMeasure P₁]
    (P₂ : Measure Θ₂) [IsProbabilityMeasure P₂] {J : Θ₁ → Finset ι} (hJ : Measurable J)
    {F : Θ₁ × Θ₂ → (ι → α) → γ} (hF : Measurable (Function.uncurry F))
    {c : γ × γ → ℝ≥0∞} (hc : Measurable c) {w : Θ₁ → Θ₂ → ι → ℝ≥0∞}
    (hw : ∀ i, Measurable fun p : Θ₁ × Θ₂ => w p.1 p.2 i) {B : Θ₁ × Θ₂ → ℝ≥0∞}
    (hB : Measurable B) {W : ℝ≥0∞} (hW : W ≠ ⊤)
    (hFG : ∀ ϑ x y, c (F ϑ x, F ϑ y) ≤ ∑ i ∈ J ϑ.1, w ϑ.1 ϑ.2 i * edist (x i) (y i) + B ϑ)
    (hwJ : ∀ ϑ₁, ∀ i ∈ J ϑ₁, ∫⁻ ϑ₂, w ϑ₁ ϑ₂ i ∂P₂ ≤ W)
    (ν μ : Measure (ι → α)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {D : Finset ι → ℝ≥0∞}
    (hD : ∀ s, transportCost (fun z : (ι → α) × (ι → α) => ∑ i ∈ s, edist (z.1 i) (z.2 i)) ν μ ≤
      D s) :
    transportCost c (((P₁.prod P₂).prod ν).map (Function.uncurry F))
        (((P₁.prod P₂).prod μ).map (Function.uncurry F)) ≤
      W * ∫⁻ ϑ₁, D (J ϑ₁) ∂P₁ + ∫⁻ ϑ, B ϑ ∂P₁.prod P₂ :=
  transportCost_map_prod_le_of_prod_weights_of_ae_mem P₁ P₂ hJ hF hc hw hB hW (C := Set.univ)
    (fun ϑ x _ y _ => hFG ϑ x y) hwJ ν μ (ae_of_all _ fun _ => trivial)
    (ae_of_all _ fun _ => trivial) hD

/-- **The mixture coupling with an exceptional set of structures.** As
`transportCost_map_prod_le_of_prod_weights_of_ae_mem`, but the Lipschitz-type bound and the bound on
the mean weights are only required for `ϑ₁ ∉ S`; for `ϑ₁ ∈ S` the cost is at most `M`. The transport
cost is then at most `W ∫ D (J ϑ₁) dP₁ + M P₁(S)`. In Talagrand's Proposition 6.4.4 the set `S` is
the rare event `Ω`. -/
theorem transportCost_map_prod_le_of_prod_weights_off_set {Θ₁ Θ₂ ι α : Type*} [Finite ι]
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] [MeasurableSpace α] [PseudoEMetricSpace α]
    [BorelSpace α] [SecondCountableTopology α] [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)] (P₁ : Measure Θ₁) [IsFiniteMeasure P₁]
    (P₂ : Measure Θ₂) [IsProbabilityMeasure P₂] {J : Θ₁ → Finset ι} (hJ : Measurable J)
    {F : Θ₁ × Θ₂ → (ι → α) → γ} (hF : Measurable (Function.uncurry F))
    {c : γ × γ → ℝ≥0∞} (hc : Measurable c) {w : Θ₁ → Θ₂ → ι → ℝ≥0∞}
    (hw : ∀ i, Measurable fun p : Θ₁ × Θ₂ => w p.1 p.2 i) {S : Set Θ₁} (hS : MeasurableSet S)
    {M W : ℝ≥0∞} (hW : W ≠ ⊤) {C : Set (ι → α)}
    (hM : ∀ ϑ : Θ₁ × Θ₂, ϑ.1 ∈ S → ∀ x ∈ C, ∀ y ∈ C, c (F ϑ x, F ϑ y) ≤ M)
    (hFG : ∀ ϑ : Θ₁ × Θ₂, ϑ.1 ∉ S → ∀ x ∈ C, ∀ y ∈ C,
      c (F ϑ x, F ϑ y) ≤ ∑ i ∈ J ϑ.1, w ϑ.1 ϑ.2 i * edist (x i) (y i))
    (hwJ : ∀ ϑ₁ ∉ S, ∀ i ∈ J ϑ₁, ∫⁻ ϑ₂, w ϑ₁ ϑ₂ i ∂P₂ ≤ W)
    (ν μ : Measure (ι → α)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνC : ∀ᵐ x ∂ν, x ∈ C) (hμC : ∀ᵐ y ∂μ, y ∈ C) {D : Finset ι → ℝ≥0∞}
    (hD : ∀ s, transportCost (fun z : (ι → α) × (ι → α) => ∑ i ∈ s, edist (z.1 i) (z.2 i)) ν μ ≤
      D s) :
    transportCost c (((P₁.prod P₂).prod ν).map (Function.uncurry F))
        (((P₁.prod P₂).prod μ).map (Function.uncurry F)) ≤
      W * ∫⁻ ϑ₁, D (J ϑ₁) ∂P₁ + M * P₁ S := by
  have hS' : MeasurableSet (Prod.fst ⁻¹' S : Set (Θ₁ × Θ₂)) := measurable_fst hS
  refine (transportCost_map_prod_le_of_prod_weights_of_ae_mem P₁ P₂ hJ hF hc
    (w := fun ϑ₁ ϑ₂ i => (Prod.fst ⁻¹' S)ᶜ.indicator (fun ϑ => w ϑ.1 ϑ.2 i) (ϑ₁, ϑ₂))
    (fun i => (hw i).indicator hS'.compl) (B := (Prod.fst ⁻¹' S).indicator fun _ => M)
    (measurable_const.indicator hS') hW (fun ϑ x hx y hy => ?_) (fun ϑ₁ i hi => ?_)
    ν μ hνC hμC hD).trans_eq ?_
  · by_cases h : ϑ.1 ∈ S
    · simpa [Set.indicator, h] using hM ϑ h x hx y hy
    · simpa [Set.indicator, h] using hFG ϑ h x hx y hy
  · by_cases h : ϑ₁ ∈ S
    · simp [Set.indicator, h]
    · simpa [Set.indicator, h] using hwJ ϑ₁ h i hi
  · rw [lintegral_indicator_const hS',
      (measurePreserving_fst (μ := P₁) (ν := P₂)).measure_preimage hS.nullMeasurableSet]

end Mixture

end MeasureTheory
