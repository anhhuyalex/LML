/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ContactPointPerturbation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EnrichedMeanLogPartition
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The Ghirlanda–Guerra identities for the finite-leaf enriched model

At parameters where the mean log-partition function of the enriched model has a small second
difference in one coefficient of the perturbation, the Ghirlanda–Guerra identities hold up to a
small error for the matching mixed monomial of the spin overlap and the tree overlap. This is
Lemma 5.5 of the paper for a fixed size.

## Main declarations

* `SpinGlasses.abs_enriched_ghirlandaGuerra_defect_le_of_random_weights`: leaf weights that depend
  on an independent random parameter.
* `SpinGlasses.abs_enriched_ghirlandaGuerra_defect_le`: fixed leaf weights.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r N : ℕ} {V : Type*} [DecidableEq V]
  {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **Joint Ghirlanda–Guerra defect bound for the finite-leaf enriched model with random
weights** (OpenAI, Lemma 5.5, finite-`N` estimate): the weights `w ω_c` depend measurably on an
independent parameter `ω_c` with law `μ`, and all the means and deviations are taken over `ω_c`
and the rest of the disorder jointly. Let the log-partition function without the perturbation be
integrable. If the second difference in coordinate `p` with step `s > 0`
of the joint mean is at most `κ`, and the joint mean absolute deviation at `u p` and `u p ± s` is
at most `v`, then for any `|Φ| ≤ 1` of `n` replicas the defect for the mixed monomial
`R^{p.1} T^{p.2}` is at most `(log 2 + κ + 3 v) / (s u_p b_p²)`. -/
theorem abs_enriched_ghirlandaGuerra_defect_le_of_random_weights (hN : N ≠ 0)
    {L : Finset (Fin r → V)} [Nonempty L] [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → (Fin N → ℤˣ) × L → ℝ}
    (hw : ∀ x, Measurable fun ω => w ω x)
    {h : Fin (r + 1) → ℝ} {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ q, 0 ≤ b q) {K : ℝ}
    (hu : ∀ q, |u q| ≤ K) {p : ℕ × ℕ} (hbp : 0 < b p) (hup : 0 < u p) {s κ v : ℝ} (hs : 0 < s)
    (rPo : ℝ≥0)
    (hint : Integrable (fun q : Ω × (ℕ ×
      ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳))) =>
        enrichedLogPartition f (w q.1) h b 0 q.2.1 q.2.2)
      (μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L, ρ])))
    (hv : ∀ y0 ∈ ({u p - s, u p, u p + s} : Set ℝ),
      ∫ q, |enrichedLogPartition f (w q.1) h b (update u p y0) q.2.1 q.2.2 -
        ∫ q', enrichedLogPartition f (w q'.1) h b (update u p y0) q'.2.1 q'.2.2
          ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L, ρ]))|
        ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L, ρ])) ≤ v)
    (hκ : ∫ q, enrichedLogPartition f (w q.1) h b (update u p (u p + s)) q.2.1 q.2.2
          ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L, ρ])) +
        ∫ q, enrichedLogPartition f (w q.1) h b (update u p (u p - s)) q.2.1 q.2.2
          ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L, ρ])) -
        2 * ∫ q, enrichedLogPartition f (w q.1) h b u q.2.1 q.2.2
          ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L, ρ])) ≤ κ)
    {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R)
    {Φ : (R → (Fin N → ℤˣ) × L) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    |(∫ q, ∫ σ, Φ (fun i => σ (some i)) *
        (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, p, σ (some r₀), σ (some i)] -
          Fintype.card R * overlapMonomial[N, r, p, σ (some r₀), σ none])
        ∂(Measure.pi fun _ : Option R => enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2])
        ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L, ρ]))) +
      (∫ q, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2])
        ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L, ρ]))) *
      (∫ q, ∫ σ, overlapMonomial[N, r, p, σ 0, σ 1]
        ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2])
        ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L, ρ])))| ≤
      (Real.log 2 + κ + 3 * v) / (s * u p * b p ^ 2) := by
  set PF := fieldLaw[N, L]
  set PJ := perturbLaw[N, L]
  set PX := patternSeqLaw[ρ]
  -- Reorder `μ × (Po × ((PF × PJ) × PX))` to `(μ × (Po × (PF × PX))) × PJ`.
  let e : Ω × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳))) ≃ᵐ
      (Ω × (ℕ × (FieldDisorder N L × (ℕ → 𝒳)))) × JointPerturbDisorder N L :=
    ((MeasurableEquiv.refl Ω).prodCongr (((MeasurableEquiv.refl ℕ).prodCongr
      ((MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr
        MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodAssoc.symm)).trans
      MeasurableEquiv.prodAssoc.symm)).trans MeasurableEquiv.prodAssoc.symm
  have he_apply : ∀ q : Ω × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → 𝒳))), e q = ((q.1, (q.2.1, (q.2.2.1.1, q.2.2.2))), q.2.2.1.2) := fun _ => rfl
  have he_mp : MeasurePreserving e (μ.prod ((poissonMeasure rPo).prod ((PF.prod PJ).prod PX)))
      ((μ.prod ((poissonMeasure rPo).prod (PF.prod PX))).prod PJ) :=
    (measurePreserving_prodAssoc μ ((poissonMeasure rPo).prod (PF.prod PX)) PJ).symm.comp
      ((MeasurePreserving.id μ).prod
        ((measurePreserving_prodAssoc (poissonMeasure rPo) (PF.prod PX) PJ).symm.comp
          ((MeasurePreserving.id (poissonMeasure rPo)).prod
            (measurePreserving_prodRightComm PF PJ PX))))
  let H : (Ω × (ℕ × (FieldDisorder N L × (ℕ → 𝒳)))) → ((Fin N → ℤˣ) × L) → ℝ :=
    fun ω₀ x => Real.log (w ω₀.1 x) - N * h (Fin.last r) / 2 +
      hierarchicalFieldVec h x ⬝ᵥ ω₀.2.2.1 +
      ∑ j ∈ Finset.range ω₀.2.1, f x.1 (ω₀.2.2.2 j)
  have hHm : ∀ x, Measurable fun ω₀ : Ω × (ℕ × (FieldDisorder N L × (ℕ → 𝒳))) =>
      H ω₀ x := fun x => by
    have hn : Measurable fun ω₀ : ℕ × (FieldDisorder N L × (ℕ → 𝒳)) =>
        ∑ j ∈ Finset.range ω₀.1, f x.1 (ω₀.2.2 j) :=
      measurable_from_prod_countable_right fun n => by dsimp only; fun_prop
    exact (((Real.measurable_log.comp ((hw x).comp measurable_fst)).sub measurable_const).add
      (by simp only [dotProduct]; fun_prop)).add (hn.comp measurable_snd)
  have hdef := abs_perturbation_defect_le_of_second_difference_of_measurePreserving e he_mp
    (H := H) (c := jointMonomialVec (N := N) (L := L)) (b := b) hHm
    (hint.congr (ae_of_all _ fun q => enrichedLogPartition_zero_perturbation ..)) hb hb0
    (dotProduct_jointMonomialVec_self hN)
    (G := fun y q => enrichedGibbs[N, f, w q.1, h, b, y, q.2.1, q.2.2])
    (fun y q => by
      refine congrArg _ (funext fun x => ?_)
      rw [enrichedBaseEnergy]
      exact add_right_comm _ _ _)
    (φ := fun y q => enrichedLogPartition f (w q.1) h b y q.2.1 q.2.2)
    (fun y q => enrichedLogPartition_eq_log_sum_exp_add_perturbation ..) hu hbp hup hs hv hκ r₀ hΦ
  simpa only [dotProduct_jointMonomialVec] using hdef

/-- **Fixed-size joint Ghirlanda–Guerra defect bound for the finite-leaf enriched model**
(OpenAI, Lemma 5.5, finite-`N` estimate): at a parameter `u` bounded by `K` with `u p > 0`, if
the second difference of `enrichedMeanLogPartition` in coordinate `p` with step `s > 0` is at most
`κ` and `|u p ± s| ≤ K`, then for any `|Φ| ≤ 1` of `n` replicas, the Ghirlanda–Guerra defect for
the mixed monomial `R^{p.1} T^{p.2}` under the Poissonized enriched Gibbs measure is at most
`(Real.log 2 + κ + 3 * √(N * h r + K² * ∑ b² + 2 * C² * (N * t).toNNReal)) / (s * u p * b p²)`.
The case of constant weights of `abs_enriched_ghirlandaGuerra_defect_le_of_random_weights`.
-/
theorem abs_enriched_ghirlandaGuerra_defect_le (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    (w : (Fin N → ℤˣ) × L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ q, 0 ≤ b q) {K : ℝ} (hu : ∀ q, |u q| ≤ K)
    {p : ℕ × ℕ} (hbp : 0 < b p) (hup : 0 < u p) {s κ : ℝ} (hs : 0 < s)
    (hplusK : |u p + s| ≤ K) (hminusK : |u p - s| ≤ K) (t : ℝ)
    (hκ : enrichedMeanLogPartition (N := N) ρ f w b t h (Function.update u p (u p + s)) +
      enrichedMeanLogPartition (N := N) ρ f w b t h (Function.update u p (u p - s)) -
      2 * enrichedMeanLogPartition (N := N) ρ f w b t h u ≤ κ)
    {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R)
    {Φ : (R → (Fin N → ℤˣ) × L) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    |(∫ d, ∫ σ, Φ (fun i => σ (some i)) *
        (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, p, σ (some r₀), σ (some i)] -
          Fintype.card R * overlapMonomial[N, r, p, σ (some r₀), σ none])
        ∂(Measure.pi fun _ : Option R => enrichedGibbs[N, f, w, h, b, u, d.1, d.2])
        ∂(poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]) +
      (∫ d, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w, h, b, u, d.1, d.2])
        ∂(poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]) *
      (∫ d, ∫ σ, overlapMonomial[N, r, p, σ 0, σ 1]
        ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs[N, f, w, h, b, u, d.1, d.2])
        ∂(poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])| ≤
      (Real.log 2 + κ + 3 * √(N * h (Fin.last r) + K ^ 2 * ∑' q, b q ^ 2 +
        2 * (C : ℝ) ^ 2 * (N * t).toNNReal)) / (s * u p * b p ^ 2) := by
  have hsnd := fun g : Unit × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → 𝒳))) → ℝ => (Measure.dirac_prod (ν := (poissonMeasure (N * t).toNNReal).prod
        enrichedLaw[N, L, ρ]) ()) ▸ (measurableEmbedding_prodMk_left ()).integral_map
          (μ := (poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]) g
  have hupd : ∀ y0, |y0| ≤ K → ∀ q, |update u p y0 q| ≤ K := fun y0 hy0 =>
    (Function.forall_update_iff u fun _ z => |z| ≤ K).2 ⟨hy0, fun q _ => hu q⟩
  have hmemLp := fun (y : ℕ × ℕ → ℝ) (hy : ∀ q, |y q| ≤ K) =>
    memLp_two_enrichedLogPartition_poisson (ρ := ρ) hN hf hC w h0 hm hb hb0 hy (N * t).toNNReal
  have hmean : ∀ y, (∀ q, |y q| ≤ K) → ∫ q : Unit × _, enrichedLogPartition f w h b y q.2.1 q.2.2
      ∂(Measure.dirac ()).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]) =
      enrichedMeanLogPartition (N := N) ρ f w b t h y := fun y hy => by
    rw [hsnd]
    exact integral_prod _ ((hmemLp y hy).integrable one_le_two)
  have hdef := abs_enriched_ghirlandaGuerra_defect_le_of_random_weights hN hf
    (μ := Measure.dirac ()) (w := fun _ => w) (κ := κ) (fun _ => measurable_const) hb hb0 hu hbp
    hup hs
    (N * t).toNNReal (((hmemLp 0 fun q => by
      simpa using (abs_nonneg _).trans (hu q)).integrable one_le_two).comp_snd _)
    (v := √(N * h (Fin.last r) + K ^ 2 * ∑' q, b q ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal))
    (fun y0 hy0 => by
      have hy := hupd y0 (by rcases hy0 with rfl | rfl | rfl <;> first | assumption | exact hu p)
      rw [hsnd, hsnd]
      exact integral_abs_enrichedLogPartition_sub_le_poisson hN hf hC w h0 hm hb hb0 hy _)
    (by rw [hmean _ (hupd _ hplusK), hmean _ (hupd _ hminusK), hmean _ hu]; exact hκ) r₀ hΦ
  rw [hsnd, hsnd, hsnd] at hdef
  exact hdef

end SpinGlasses
