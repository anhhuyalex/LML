/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostContraction
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiProdAe
public import Mathlib.Probability.ProductMeasure

/-!
# Transport-cost contraction for operators built from Poisson clauses

Talagrand's operators `T` of Sections 6.3 and 6.6 send a law `μ` of "cavity values" to the law of a
random variable `F r t X`, where the number of clauses `r` is Poisson of mean `γ`, the clause
parameters `t j` are i.i.d. of law `ν`, and the cavity values `X (j, k)` (`k < q`) are i.i.d. of law
`μ`, all independent. If `F` is Lipschitz in the cavity values of the clause `j` with constant
`a (t j)` (on a measurable set `C` of admissible values), then `T` contracts the transport cost of
the distance by the factor `γ q ∫ a dν`
(`transportCost_map_poissonClauses_le`). The proof pushes a coupling of `μ₁, μ₂` forward through
the pair of maps `(r, t, X) ↦ F r t X` (the expected cost of the coupling is bounded by
`lintegral_poissonClauses_edist_le`).

This is the model-free core of the contraction estimates (6.56)-(6.59) (Ising spins) and (6.139)
(continuous spins) of Talagrand's book.

## Main declarations

* `MeasureTheory.map_poissonClauses_map_coords`: the operator commutes with a coordinatewise map.
* `MeasureTheory.lintegral_poissonClauses_edist_le`: the expected cost of a coupling.
* `MeasureTheory.transportCost_map_poissonClauses_le`: the contraction.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Sections 6.3 and 6.6.
-/

@[expose] public section

open TauCeti

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory

variable {T W Y : Type*} [MeasurableSpace T] [MeasurableSpace W] [MeasurableSpace Y]

/-- **Pushing a coupling through the coordinates.** The operator applied to the image of `π`
under a measurable `g` is the image of the operator applied to `π` by `g` on the coordinates. -/
theorem map_poissonClauses_map_coords_eq {V : Type*} [MeasurableSpace V]
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (π : Measure V) [IsProbabilityMeasure π] {g : V → Y} (hg : Measurable g) :
    (poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => π.map g)) =
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => π))).map
          (Prod.map id (Prod.map id fun (z : ℕ × ℕ → V) i => g (z i))) := by
  have hG : Measurable fun (z : ℕ × ℕ → V) i => g (z i) := measurable_pi_iff.2 fun i =>
    hg.comp (measurable_pi_apply i)
  have h1 : Measure.infinitePi (fun _ : ℕ × ℕ => π.map g) =
      (Measure.infinitePi fun _ : ℕ × ℕ => π).map fun z i => g (z i) :=
    (Measure.infinitePi_map_pi (μ := fun _ : ℕ × ℕ => π) (f := fun _ => g) fun _ => hg).symm
  rw [h1, ← Measure.map_id (μ := Measure.infinitePi fun _ : ℕ => ν),
    Measure.map_prod_map _ _ measurable_id hG, ← Measure.map_id (μ := poissonMeasure γ),
    Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hG)]
  simp

/-- The image of the operator applied to `π` under a coordinatewise map `g` is the operator
applied to `π.map g`, provided `F` is almost everywhere measurable for the latter. -/
theorem map_poissonClauses_map_coords {W : Type*} [MeasurableSpace W]
    {F : ℕ → (ℕ → T) → (ℕ × ℕ → Y) → W}
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0) {V : Type*} [MeasurableSpace V]
    (π : Measure V) [IsProbabilityMeasure π] {g : V → Y} (hg : Measurable g)
    (hF : AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → Y)) => F p.1 p.2.1 p.2.2)
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => π.map g)))) :
    ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => π))).map
        (fun p => F p.1 p.2.1 fun i => g (p.2.2 i)) =
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => π.map g))).map
          (fun p => F p.1 p.2.1 p.2.2) := by
  have hG : Measurable fun (z : ℕ × ℕ → V) i => g (z i) := measurable_pi_iff.2 fun i =>
    hg.comp (measurable_pi_apply i)
  have h2 := map_poissonClauses_map_coords_eq ν γ π hg
  rw [h2] at hF ⊢
  rw [hF.map_map_of_aemeasurable
    (measurable_id.prodMap (measurable_id.prodMap hG)).aemeasurable]
  rfl

/-- The expected sum over all clause slots is the expected number of slots times the mean
product of a mark function and an independent slot function. -/
theorem lintegral_poissonClauses_sum (q : ℕ)
    {a : T → ℝ≥0∞} (ha : Measurable a) {b : W → ℝ≥0∞} (hb : Measurable b)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0) (μ : Measure W)
    [IsProbabilityMeasure μ] :
    ∫⁻ p : ℕ × ((ℕ → T) × (ℕ × ℕ → W)),
        ∑ i : Fin p.1 × Fin q, a (p.2.1 i.1) * b (p.2.2 (i.1, i.2))
      ∂((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => μ))) =
      γ * q * (∫⁻ t, a t ∂ν) * ∫⁻ w, b w ∂μ := by
  set G : ℕ × ((ℕ → T) × (ℕ × ℕ → W)) → ℝ≥0∞ := fun p =>
    ∑ i : Fin p.1 × Fin q, a (p.2.1 i.1) * b (p.2.2 (i.1, i.2)) with hG
  have hterm_m : ∀ (r : ℕ) (i : Fin r × Fin q), Measurable
      fun u : (ℕ → T) × (ℕ × ℕ → W) => a (u.1 i.1) * b (u.2 (i.1, i.2)) := fun r i =>
    (ha.comp ((measurable_pi_apply (i.1 : ℕ)).comp measurable_fst)).mul
      (hb.comp ((measurable_pi_apply ((i.1 : ℕ), (i.2 : ℕ))).comp measurable_snd))
  have hGm : Measurable G := measurable_from_prod_countable_right fun r =>
    Finset.measurable_sum Finset.univ fun i _ => hterm_m r i
  have hinner : ∀ r : ℕ, ∫⁻ u, G (r, u) ∂((Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => μ)) = r * q * ((∫⁻ t, a t ∂ν) * ∫⁻ w, b w ∂μ) := by
    intro r
    simp only [hG]
    rw [lintegral_finsetSum (f := fun (i : Fin r × Fin q) (u : (ℕ → T) × (ℕ × ℕ → W)) =>
      a (u.1 i.1) * b (u.2 (i.1, i.2))) Finset.univ fun i _ => hterm_m r i]
    have hterm : ∀ i : Fin r × Fin q, ∫⁻ u, a (u.1 i.1) * b (u.2 (i.1, i.2))
        ∂((Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)) =
        (∫⁻ t, a t ∂ν) * ∫⁻ w, b w ∂μ := fun i => by
      rw [lintegral_prod_mul (f := fun t : ℕ → T => a (t i.1))
        (g := fun z : ℕ × ℕ → W => b (z (i.1, i.2)))
        (ha.comp (measurable_pi_apply _)).aemeasurable
        (hb.comp (measurable_pi_apply _)).aemeasurable]
      congr 1
      · exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) (i.1 : ℕ)).lintegral_comp ha
      · exact (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ => μ) _).lintegral_comp hb
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  calc _ = ∫⁻ r, ∫⁻ u, G (r, u) ∂((Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => μ)) ∂poissonMeasure γ :=
        lintegral_prod _ hGm.aemeasurable
    _ = γ * q * ((∫⁻ t, a t ∂ν) * ∫⁻ w, b w ∂μ) := by
        simp only [hinner]
        rw [lintegral_mul_const _ (by fun_prop), lintegral_mul_const _ (by fun_prop),
          TauCeti.Probability.lintegral_natCast_poissonMeasure]
    _ = _ := by ring


/-- A coupling is concentrated on the product of the sets supporting its marginals. -/
theorem Measure.prod_set_eq_one_of_fst_snd {π : Measure (W × Y)} [IsProbabilityMeasure π]
    {C : Set W} {D : Set Y} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h₁ : π.fst C = 1) (h₂ : π.snd D = 1) : π (C ×ˢ D) = 1 := by
  have ha : ∀ᵐ p ∂π, p.1 ∈ C := ae_of_ae_map measurable_fst.aemeasurable
    ((prob_compl_eq_zero_iff hC).2 h₁ |> ae_iff.2)
  have hb : ∀ᵐ p ∂π, p.2 ∈ D := ae_of_ae_map measurable_snd.aemeasurable
    ((prob_compl_eq_zero_iff hD).2 h₂ |> ae_iff.2)
  exact (prob_compl_eq_zero_iff (hC.prod hD)).1 (ae_iff.1 (ha.and hb))

section Contraction

variable [PseudoEMetricSpace W] [BorelSpace W] [SecondCountableTopology W]
  [PseudoEMetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
/-- **The expected cost of a coupling of the cavity arrays.** Under `Po(γ) ⊗ ν^ℕ ⊗ π^{ℕ×ℕ}`, for a
coupling `π` of cavity values concentrated on `C × C`, the expected distance between `F` evaluated
at the first and at the second coordinates of the array is at most `γ q (∫ a dν) ∫ edist dπ`. -/
theorem lintegral_poissonClauses_edist_le {q : ℕ} {F : ℕ → (ℕ → T) → (ℕ × ℕ → W) → Y}
    {a : T → ℝ≥0∞} (ha : Measurable a) (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    {C : Set W} (hC : MeasurableSet C)
    (hF : ∀ r t (X X' : ℕ × ℕ → W), (∀ i, X i ∈ C) → (∀ i, X' i ∈ C) →
      edist (F r t X) (F r t X') ≤
        ∑ i : Fin r × Fin q, a (t i.1) * edist (X (i.1, i.2)) (X' (i.1, i.2)))
    (π : Measure (W × W)) [IsProbabilityMeasure π] (hπ : π (C ×ˢ C) = 1) :
    ∫⁻ p, edist (F p.1 p.2.1 fun i => (p.2.2 i).1) (F p.1 p.2.1 fun i => (p.2.2 i).2)
      ∂((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => π))) ≤
      γ * q * (∫⁻ t, a t ∂ν) * ∫⁻ w, edist w.1 w.2 ∂π := by
  have hae := Measure.ae_forall_mem_prod_prod_infinitePi (ι := ℕ × ℕ) (poissonMeasure γ)
    (Measure.infinitePi fun _ : ℕ => ν) π (hC.prod hC) hπ
  refine (lintegral_mono_ae ?_).trans_eq
    (lintegral_poissonClauses_sum q ha (measurable_edist.comp measurable_id) ν γ π)
  filter_upwards [hae] with p hp
  exact hF p.1 p.2.1 _ _ (fun i => (hp i).1) fun i => (hp i).2

omit [PseudoEMetricSpace W] [BorelSpace W] [SecondCountableTopology W] in
/-- A coupling of input laws induces a coupling of the output laws using the same clause counts
and marks on both sides. Its expected output distance bounds the transport cost. -/
theorem transportCost_map_poissonClauses_le_of_coupling
    {F : ℕ → (ℕ → T) → (ℕ × ℕ → W) → Y}
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    {μ₁ μ₂ : Measure W} (π : Measure (W × W)) [IsProbabilityMeasure π]
    (hπ₁ : π.fst = μ₁) (hπ₂ : π.snd = μ₂)
    (hFm₁ : AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W)) => F p.1 p.2.1 p.2.2)
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => μ₁))))
    (hFm₂ : AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W)) => F p.1 p.2.1 p.2.2)
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => μ₂)))) :
    transportCost (fun z => edist z.1 z.2)
        (((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => μ₁))).map fun p => F p.1 p.2.1 p.2.2)
        (((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => μ₂))).map fun p => F p.1 p.2.1 p.2.2) ≤
      ∫⁻ p, edist (F p.1 p.2.1 fun i => (p.2.2 i).1) (F p.1 p.2.1 fun i => (p.2.2 i).2)
        ∂((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => π))) := by
  set Q := (poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => π)) with hQ
  have hm₁ : Measurable fun (z : ℕ × ℕ → W × W) i => (z i).1 :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
  have hm₂ : Measurable fun (z : ℕ × ℕ → W × W) i => (z i).2 :=
    measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i)
  have hF₁' : AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W)) => F p.1 p.2.1 p.2.2)
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => π.map Prod.fst))) := by
    rw [← Measure.fst, hπ₁]
    exact hFm₁
  have hF₂' : AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W)) => F p.1 p.2.1 p.2.2)
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => π.map Prod.snd))) := by
    rw [← Measure.snd, hπ₂]
    exact hFm₂
  have hmap₁ := map_poissonClauses_map_coords_eq ν γ π (measurable_fst (α := W) (β := W))
  have hmap₂ := map_poissonClauses_map_coords_eq ν γ π (measurable_snd (α := W) (β := W))
  have hF₁ : AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W × W)) =>
      F p.1 p.2.1 fun i => (p.2.2 i).1) Q := by
    rw [hmap₁] at hF₁'
    exact hF₁'.comp_measurable (measurable_id.prodMap (measurable_id.prodMap hm₁))
  have hF₂ : AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W × W)) =>
      F p.1 p.2.1 fun i => (p.2.2 i).2) Q := by
    rw [hmap₂] at hF₂'
    exact hF₂'.comp_measurable (measurable_id.prodMap (measurable_id.prodMap hm₂))
  have e₁ : Q.map (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W × W)) => F p.1 p.2.1 fun i => (p.2.2 i).1) =
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => μ₁))).map fun p => F p.1 p.2.1 p.2.2 := by
    rw [← hπ₁]
    exact map_poissonClauses_map_coords ν γ π measurable_fst hF₁'
  have e₂ : Q.map (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W × W)) => F p.1 p.2.1 fun i => (p.2.2 i).2) =
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => μ₂))).map fun p => F p.1 p.2.1 p.2.2 := by
    rw [← hπ₂]
    exact map_poissonClauses_map_coords ν γ π measurable_snd hF₂'
  exact transportCost_le_lintegral_of_hasLaw_of_hasLaw ⟨hF₁, e₁⟩ ⟨hF₂, e₂⟩
    (measurable_edist (E := Y))

/-- **Contraction of a Poisson clause operator for the transport cost.** Let `F r t X` depend on a
number `r` of clauses, clause parameters `t j ~ ν` and an array `X (j, k)` of cavity values, and let
`T μ` be the law of `F r t X` for `r ~ Po(γ)`, `t j ~ ν` and `X (j, k) ~ μ`, all independent. If `F`
is Lipschitz in the cavity values of the clause `j` with constant `a (t j)` for each of the `q`
cavity values, for values in a measurable set `C`, then `T` contracts the transport cost between
probability measures concentrated on `C` by the factor `γ q ∫ a dν`. The cavity values and the
output live in two different metric spaces `W` and `Y`; the pushforward of a coupling of
`μ₁, μ₂` is a coupling of `T μ₁, T μ₂`. -/
theorem transportCost_map_poissonClauses_le {q : ℕ} {F : ℕ → (ℕ → T) → (ℕ × ℕ → W) → Y}
    {a : T → ℝ≥0∞} (ha : Measurable a) (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    {C : Set W} (hC : MeasurableSet C)
    (hFm : ∀ ρ : Measure W, IsProbabilityMeasure ρ → ρ C = 1 →
      AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W)) => F p.1 p.2.1 p.2.2)
        ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => ρ))))
    (hF : ∀ r t (X X' : ℕ × ℕ → W), (∀ i, X i ∈ C) → (∀ i, X' i ∈ C) →
      edist (F r t X) (F r t X') ≤
        ∑ i : Fin r × Fin q, a (t i.1) * edist (X (i.1, i.2)) (X' (i.1, i.2)))
    (hA : ∫⁻ t, a t ∂ν ≠ ∞) (μ₁ μ₂ : Measure W) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (h₁ : μ₁ C = 1) (h₂ : μ₂ C = 1) :
    transportCost (fun z => edist z.1 z.2)
        (((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => μ₁))).map fun p => F p.1 p.2.1 p.2.2)
        (((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => μ₂))).map fun p => F p.1 p.2.1 p.2.2) ≤
      γ * q * (∫⁻ t, a t ∂ν) * transportCost (fun z => edist z.1 z.2) μ₁ μ₂ := by
  refine le_mul_transportCost_of_forall_coupling (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top q)) hA) fun π ⟨hπ₁, hπ₂⟩ => ?_
  have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, hπ₁]; exact measure_univ⟩
  have hπC := Measure.prod_set_eq_one_of_fst_snd hC hC (hπ₁.symm ▸ h₁) (hπ₂.symm ▸ h₂)
  exact (transportCost_map_poissonClauses_le_of_coupling ν γ π hπ₁ hπ₂
    (hFm μ₁ inferInstance h₁) (hFm μ₂ inferInstance h₂)).trans
    (lintegral_poissonClauses_edist_le ha ν γ hC hF π hπC)

end Contraction

end MeasureTheory
