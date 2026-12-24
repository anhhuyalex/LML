/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Independence.Integration

/-!
# Conditional expectations given a noisy observation

Let `X` be an integrable real variable, `Y` a variable with values in any measurable space, and `W`
a variable with values in a metrizable space.  When is `E[X | Y, W]` equal to zero, compared with
`E[X | Y, W']` for a perturbation `W'` of `W`?

## Main results

* `MeasureTheory.condExp_prodMk_ae_eq_zero_of_forall_integral_eq_zero`: `E[X | Y, W] = 0` as soon
  as `E[X 1_A(Y) k(W)] = 0` for all measurable sets `A` and bounded continuous functions `k`.
* `MeasureTheory.condExp_prodMk_ae_eq_zero_of_frequently_tendsto`: if `E[X | Y, W i] = 0` along
  observations `W i` which tend to `W` almost surely, then `E[X | Y, W] = 0`.
* `MeasureTheory.condExp_prodMk_add_smul_ae_eq_zero_of_indepFun`: adding independent noise to `W`
  keeps `E[X | Y, W] = 0`.
* `MeasureTheory.condExp_prodMk_ae_eq_zero_iff_frequently_add_smul`: with independent noise,
  `E[X | Y, W] = 0` if and only if `E[X | Y, W + t N] = 0` for arbitrarily small `t > 0`.

## References

The statements are used for the conditionally trivial directions of B. Loureiro, *Statistical
physics of learning* (habilitation thesis), Definition 4.3.1.  They are not stated there.
-/

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace MeasureTheory

variable {Ω 𝓨 𝓦 : Type*} {mΩ : MeasurableSpace Ω} {m𝓨 : MeasurableSpace 𝓨}
  {P : Measure Ω} {X : Ω → ℝ} {Y : Ω → 𝓨}

section Metrizable

variable [TopologicalSpace 𝓦] [MeasurableSpace 𝓦] [BorelSpace 𝓦] {W : Ω → 𝓦}

/-- The test function `X 1_A(Y) k(W)` is integrable. -/
lemma Integrable.mul_indicator_mul_boundedContinuousFunction (hX : Integrable X P)
    (hY : Measurable Y) (hW : Measurable W) {A : Set 𝓨} (hA : MeasurableSet A) (k : 𝓦 →ᵇ ℝ) :
    Integrable (fun ω ↦ X ω * (A.indicator 1 (Y ω) * k (W ω))) P := by
  refine hX.mul_bdd (c := ‖k‖)
    (((measurable_one.indicator hA).comp hY).mul (k.continuous.measurable.comp hW)
      |>.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  have h1 : ‖A.indicator (1 : 𝓨 → ℝ) (Y ω)‖ ≤ 1 := by
    by_cases h : Y ω ∈ A <;> simp [h]
  calc ‖A.indicator (1 : 𝓨 → ℝ) (Y ω) * k (W ω)‖ ≤ 1 * ‖k‖ := by
        rw [norm_mul]
        exact mul_le_mul h1 (k.norm_coe_le_norm _) (norm_nonneg _) zero_le_one
    _ = ‖k‖ := one_mul _

omit [TopologicalSpace 𝓦] [BorelSpace 𝓦] in
/-- If `E[X | Y, W] = 0` then `X` integrates to zero against bounded functions of `Y` and `W`. -/
lemma Integrable.integral_mul_comp_prodMk_eq_zero [IsFiniteMeasure P] (hX : Integrable X P)
    (hY : Measurable Y) (hW : Measurable W)
    (h : P[X | MeasurableSpace.comap (fun ω ↦ (Y ω, W ω)) inferInstance] =ᵐ[P] 0)
    {g : 𝓨 × 𝓦 → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ p, ‖g p‖ ≤ C) :
    ∫ ω, X ω * g (Y ω, W ω) ∂P = 0 := by
  have hm := (hY.prodMk hW).comap_le
  have hgm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, W ω)) inferInstance]
      (fun ω ↦ g (Y ω, W ω)) :=
    (hg.comp (comap_measurable _)).stronglyMeasurable
  have hint : Integrable (fun ω ↦ X ω * g (Y ω, W ω)) P :=
    hX.mul_bdd (hg.comp (hY.prodMk hW)).aestronglyMeasurable (.of_forall fun _ ↦ hgC _)
  have hpull := condExp_mul_of_stronglyMeasurable_right (μ := P) hgm hint hX
  rw [← integral_condExp hm]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hpull, h] with ω h1 h2
  rw [show (fun ω ↦ X ω * g (Y ω, W ω)) = X * fun ω ↦ g (Y ω, W ω) from rfl, h1,
    Pi.mul_apply, h2, Pi.zero_apply, zero_mul]

variable [HasOuterApproxClosed 𝓦]

/-- The push-forwards of the densities `X⁺` and `X⁻` by `(Y, W)` coincide as soon as `X` integrates
to zero against the functions `1_A(Y) k(W)`. -/
private lemma map_withDensity_ofReal_eq (hX : Integrable X P) (hY : Measurable Y)
    (hW : Measurable W)
    (h : ∀ A : Set 𝓨, MeasurableSet A → ∀ k : 𝓦 →ᵇ ℝ,
      ∫ ω, X ω * (A.indicator 1 (Y ω) * k (W ω)) ∂P = 0) :
    (P.withDensity fun ω ↦ ENNReal.ofReal (X ω)).map (fun ω ↦ (Y ω, W ω)) =
      (P.withDensity fun ω ↦ ENNReal.ofReal (-X ω)).map (fun ω ↦ (Y ω, W ω)) := by
  have := isFiniteMeasure_withDensity_ofReal hX.2
  have : IsFiniteMeasure (P.withDensity fun ω ↦ ENNReal.ofReal (-X ω)) :=
    isFiniteMeasure_withDensity_ofReal hX.neg.2
  set μ := (P.withDensity fun ω ↦ ENNReal.ofReal (X ω)).map (fun ω ↦ (Y ω, W ω))
  set ν := (P.withDensity fun ω ↦ ENNReal.ofReal (-X ω)).map (fun ω ↦ (Y ω, W ω))
  have key : ∀ A : Set 𝓨, MeasurableSet A →
      (μ.restrict (A ×ˢ Set.univ)).map Prod.snd = (ν.restrict (A ×ˢ Set.univ)).map Prod.snd := by
    intro A hA
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun k ↦ ?_
    have htest : ∀ Z : Ω → ℝ, AEMeasurable Z P →
        ∫ w, k w ∂(((P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)).map
            (fun ω ↦ (Y ω, W ω))).restrict (A ×ˢ Set.univ)).map Prod.snd =
          ∫ ω, max (Z ω) 0 * (A.indicator 1 (Y ω) * k (W ω)) ∂P := by
      intro Z hZ
      rw [integral_map measurable_snd.aemeasurable k.continuous.aestronglyMeasurable,
        ← integral_indicator (hA.prod .univ),
        integral_map (f := (A ×ˢ Set.univ).indicator fun p : 𝓨 × 𝓦 ↦ k p.2)
          (hY.prodMk hW).aemeasurable
          ((k.continuous.measurable.comp measurable_snd).indicator
            (hA.prod .univ)).aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀ hZ.ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases hω : Y ω ∈ A <;> simp [hω, ENNReal.toReal_ofReal']
    rw [htest X hX.aemeasurable, htest (fun ω ↦ -X ω) hX.neg.aemeasurable, ← sub_eq_zero,
      ← integral_sub (hX.pos_part.mul_indicator_mul_boundedContinuousFunction hY hW hA k)
        (hX.neg_part.mul_indicator_mul_boundedContinuousFunction hY hW hA k)]
    refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans (h A hA k)
    change max (X ω) 0 * _ - max (-X ω) 0 * _ = _
    rw [← sub_mul, max_zero_sub_eq_self]
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have := congrArg (fun ρ : Measure 𝓦 ↦ ρ B) (key A hA)
  simpa only [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB),
    Set.inter_comm (Prod.snd ⁻¹' B), Set.prod_eq, Set.preimage_univ, Set.inter_univ] using this

/-- `E[X | Y, W] = 0` as soon as `E[X 1_A(Y) k(W)] = 0` for all measurable sets `A` and all bounded
continuous functions `k`. -/
theorem condExp_prodMk_ae_eq_zero_of_forall_integral_eq_zero [IsFiniteMeasure P]
    (hX : Integrable X P) (hY : Measurable Y) (hW : Measurable W)
    (h : ∀ A : Set 𝓨, MeasurableSet A → ∀ k : 𝓦 →ᵇ ℝ,
      ∫ ω, X ω * (A.indicator 1 (Y ω) * k (W ω)) ∂P = 0) :
    P[X | MeasurableSpace.comap (fun ω ↦ (Y ω, W ω)) inferInstance] =ᵐ[P] 0 := by
  have hm := (hY.prodMk hW).comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hX (fun _ _ _ ↦ integrableOn_zero)
    (fun s hs _ ↦ ?_) aestronglyMeasurable_const).symm
  obtain ⟨S, hS, rfl⟩ := hs
  have hS' := (hY.prodMk hW) hS
  have heq := congrArg (fun ρ : Measure (𝓨 × 𝓦) ↦ (ρ S).toReal)
    (map_withDensity_ofReal_eq hX hY hW h)
  simp only [Measure.map_apply (hY.prodMk hW) hS, withDensity_apply _ hS'] at heq
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hX.integrableOn, heq]
  simp

/-- If `E[X | Y, W i] = 0` for observations `W i` arbitrarily far along a filter, and `W i` tends to
`W` almost surely, then `E[X | Y, W] = 0`. -/
theorem condExp_prodMk_ae_eq_zero_of_frequently_tendsto [IsFiniteMeasure P] {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {W' : ι → Ω → 𝓦} (hX : Integrable X P)
    (hY : Measurable Y) (hW : Measurable W) (hW' : ∀ i, Measurable (W' i))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun i ↦ W' i ω) l (𝓝 (W ω)))
    (h : ∃ᶠ i in l, P[X | MeasurableSpace.comap (fun ω ↦ (Y ω, W' i ω)) inferInstance] =ᵐ[P] 0) :
    P[X | MeasurableSpace.comap (fun ω ↦ (Y ω, W ω)) inferInstance] =ᵐ[P] 0 := by
  set s := {i | P[X | MeasurableSpace.comap (fun ω ↦ (Y ω, W' i ω)) inferInstance] =ᵐ[P] 0}
  have : (l ⊓ 𝓟 s).NeBot := frequently_mem_iff_neBot.mp h
  refine condExp_prodMk_ae_eq_zero_of_forall_integral_eq_zero hX hY hW fun A hA k ↦ ?_
  have htend : Tendsto (fun i ↦ ∫ ω, X ω * (A.indicator 1 (Y ω) * k (W' i ω)) ∂P) (l ⊓ 𝓟 s)
      (𝓝 (∫ ω, X ω * (A.indicator 1 (Y ω) * k (W ω)) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖X ω‖ * ‖k‖)
      (.of_forall fun i ↦ (hX.mul_indicator_mul_boundedContinuousFunction hY (hW' i) hA
        k).aestronglyMeasurable) (.of_forall fun i ↦ .of_forall fun ω ↦ ?_)
      (hX.norm.mul_const _) ?_
    · rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h1 : ‖A.indicator (1 : 𝓨 → ℝ) (Y ω)‖ ≤ 1 := by
        by_cases hω : Y ω ∈ A <;> simp [hω]
      exact (mul_le_mul h1 (k.norm_coe_le_norm _) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · filter_upwards [hlim] with ω hω
      exact (((k.continuous.tendsto _).comp (hω.mono_left inf_le_left)).const_mul _).const_mul _
  refine tendsto_nhds_unique htend (tendsto_const_nhds.congr' ?_)
  filter_upwards [mem_inf_of_right (mem_principal_self s)] with i hi
  exact (hX.integral_mul_comp_prodMk_eq_zero hY (hW' i) hi
    (g := fun p ↦ A.indicator 1 p.1 * k p.2)
    (((measurable_one.indicator hA).comp measurable_fst).mul
      (k.continuous.measurable.comp measurable_snd)) (C := ‖k‖) fun p ↦ by
      have h1 : ‖A.indicator (1 : 𝓨 → ℝ) p.1‖ ≤ 1 := by
        by_cases hp : p.1 ∈ A <;> simp [hp]
      rw [norm_mul]
      exact (mul_le_mul h1 (k.norm_coe_le_norm _) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)).symm

end Metrizable

section Noise

variable [NormedAddCommGroup 𝓦] [NormedSpace ℝ 𝓦] [MeasurableSpace 𝓦] [BorelSpace 𝓦]
  [SecondCountableTopology 𝓦] {W N : Ω → 𝓦} [IsFiniteMeasure P]

/-- Adding to the observation a noise `N` independent of `(X, Y, W)` keeps `E[X | Y, W] = 0`. -/
theorem condExp_prodMk_add_smul_ae_eq_zero_of_indepFun (hX : Integrable X P) (hY : Measurable Y)
    (hW : Measurable W) (hN : Measurable N) (hind : IndepFun (fun ω ↦ (X ω, Y ω, W ω)) N P)
    (h : P[X | MeasurableSpace.comap (fun ω ↦ (Y ω, W ω)) inferInstance] =ᵐ[P] 0) (t : ℝ) :
    P[X | MeasurableSpace.comap (fun ω ↦ (Y ω, W ω + t • N ω)) inferInstance] =ᵐ[P] 0 := by
  have hW' : Measurable fun ω ↦ W ω + t • N ω := hW.add (hN.const_smul t)
  refine condExp_prodMk_ae_eq_zero_of_forall_integral_eq_zero hX hY hW' fun A hA k ↦ ?_
  have hXm : AEMeasurable (fun ω ↦ (X ω, Y ω, W ω)) P :=
    hX.aemeasurable.prodMk (hY.aemeasurable.prodMk hW.aemeasurable)
  set F : (ℝ × 𝓨 × 𝓦) × 𝓦 → ℝ :=
    fun q ↦ q.1.1 * (A.indicator 1 q.1.2.1 * k (q.1.2.2 + t • q.2))
  have hF : Measurable F :=
    (measurable_fst.comp measurable_fst).mul
      (((measurable_one.indicator hA).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).mul
        (k.continuous.measurable.comp ((measurable_snd.comp (measurable_snd.comp
          measurable_fst)).add (measurable_snd.const_smul t))))
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hXm hN.aemeasurable).1 hind
  have hFint : Integrable F ((P.map fun ω ↦ (X ω, Y ω, W ω)).prod (P.map N)) := by
    rw [← hmap, integrable_map_measure hF.aestronglyMeasurable (hXm.prodMk hN.aemeasurable)]
    exact hX.mul_indicator_mul_boundedContinuousFunction hY hW' hA k
  change ∫ ω, F ((X ω, Y ω, W ω), N ω) ∂P = 0
  rw [← integral_map (hXm.prodMk hN.aemeasurable) hF.aestronglyMeasurable, hmap,
    integral_prod_symm F hFint]
  refine integral_eq_zero_of_ae (.of_forall fun n ↦ ?_)
  change ∫ p, F (p, n) ∂(P.map fun ω ↦ (X ω, Y ω, W ω)) = 0
  rw [integral_map (f := fun p ↦ F (p, n)) hXm
    (hF.comp measurable_prodMk_right).aestronglyMeasurable]
  refine hX.integral_mul_comp_prodMk_eq_zero hY hW h
    (g := fun p ↦ A.indicator 1 p.1 * k (p.2 + t • n))
    (((measurable_one.indicator hA).comp measurable_fst).mul
      (k.continuous.measurable.comp (measurable_snd.add_const _))) (C := ‖k‖) fun p ↦ ?_
  have h1 : ‖A.indicator (1 : 𝓨 → ℝ) p.1‖ ≤ 1 := by
    by_cases hp : p.1 ∈ A <;> simp [hp]
  rw [norm_mul]
  exact (mul_le_mul h1 (k.norm_coe_le_norm _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- **Small noise does not change whether a conditional mean vanishes.**  For `N` independent of
`(X, Y, W)`, `E[X | Y, W] = 0` if and only if `E[X | Y, W + t N] = 0` for arbitrarily small
`t > 0`. -/
theorem condExp_prodMk_ae_eq_zero_iff_frequently_add_smul (hX : Integrable X P)
    (hY : Measurable Y) (hW : Measurable W) (hN : Measurable N)
    (hind : IndepFun (fun ω ↦ (X ω, Y ω, W ω)) N P) :
    P[X | MeasurableSpace.comap (fun ω ↦ (Y ω, W ω)) inferInstance] =ᵐ[P] 0 ↔
      ∃ᶠ t in 𝓝[>] (0 : ℝ),
        P[X | MeasurableSpace.comap (fun ω ↦ (Y ω, W ω + t • N ω)) inferInstance] =ᵐ[P] 0 := by
  refine ⟨fun h ↦ (Eventually.of_forall fun t ↦
    condExp_prodMk_add_smul_ae_eq_zero_of_indepFun hX hY hW hN hind h t).frequently, fun h ↦ ?_⟩
  refine condExp_prodMk_ae_eq_zero_of_frequently_tendsto hX hY hW
    (fun t ↦ hW.add (hN.const_smul t)) (.of_forall fun ω ↦ ?_) h
  have hc : Continuous fun t : ℝ ↦ W ω + t • N ω := by fun_prop
  simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

end Noise

end MeasureTheory
