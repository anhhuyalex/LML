/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.CompleteGraphEdges
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.ReplicaSymmetricFormula
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GenericModels
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKRandomField
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
public import LeanMachineLearning.SpinGlasses.EdwardsAnderson.FreeEnergy
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs

/-!
# The Edwards–Anderson model on the complete graph

On the complete graph with `N` vertices and with the strength `β / √N` of the couplings, the
Edwards–Anderson model is the Sherrington–Kirkpatrick model. For `β² ≤ 1` its free energy converges
to `-log 2 - β² / 4`. If all degrees of a graph are at most `z`, then the free energy is at least
`-log 2 - β² / 4 + β⁴ / (8 z) - β⁶ / (6 z²)`. So for small `β ≠ 0` the distance of the two free
energies is at least of the order `1 / z`.

## Main results

* `SpinGlasses.edwardsAndersonFreeEnergy_top_eq`: the free energy on the complete graph is the one
  of the Sherrington–Kirkpatrick model.
* `SpinGlasses.tendsto_edwardsAndersonFreeEnergy_top`: the limit for `β² ≤ 1`.
* `SpinGlasses.tendsto_edwardsAndersonFreeEnergy_top_parisiInfimum`: the limit for all `β`, given by
  the Parisi formula.
* `SpinGlasses.add_le_edwardsAndersonFreeEnergy_of_tendsto_top`: the lower bound for the difference
  of the two models.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], (1.3), (1.4) and (1.9).
* [M. Aizenman, J. L. Lebowitz, D. Ruelle, *Some rigorous results on the Sherrington-Kirkpatrick
  spin glass model*, Comm. Math. Phys. 112, 1987], for the limit if `β < 1`.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Chapter 3, for the Parisi
  formula.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace SpinGlasses

/-- **The Sherrington–Kirkpatrick model is the Edwards–Anderson model on the complete graph.** The
couplings are indexed by the pairs `i < j`. -/
theorem edwardsAndersonFreeEnergy_top_eq (N : ℕ) (μ : Measure ℝ) (t : ℝ) :
    edwardsAndersonFreeEnergy (⊤ : SimpleGraph (Fin N)) μ t =
      -((N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, log (∑ σ : Fin N → ℤˣ,
        exp (t * ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)))
          ∂Measure.pi fun _ => μ) := by
  have hE (g : (⊤ : SimpleGraph (Fin N)).edgeSet → ℝ) (σ : Fin N → ℤˣ) :
      ∑ e : (⊤ : SimpleGraph (Fin N)).edgeSet,
        g e * (t * ((SimpleGraph.edgeCharacter e.val σ : ℤ) : ℝ)) =
      t * ∑ p : FinPairs N, g (SimpleGraph.ltPairsEquivEdgeSetTop p) *
        ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) := by
    rw [← SimpleGraph.ltPairsEquivEdgeSetTop.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [SimpleGraph.intCast_edgeCharacter, SimpleGraph.coe_ltPairsEquivEdgeSetTop, Sym2.map_mk,
      Sym2.mul_mk]
    ring
  have hmp := TauCeti.measurePreserving_pi_comp_equiv (fun _ => μ)
    (SimpleGraph.ltPairsEquivEdgeSetTop (V := Fin N))
  rw [edwardsAndersonFreeEnergy_def, Fintype.card_fin, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [hE]

/-- **The limit on the complete graph for `β² ≤ 1`:** the free energy converges to
`-log 2 - β² / 4`. The critical value `β² = 1` is included. -/
theorem tendsto_edwardsAndersonFreeEnergy_top {β : ℝ} (hβ : β ^ 2 ≤ 1) :
    Tendsto (fun N : ℕ => edwardsAndersonFreeEnergy (⊤ : SimpleGraph (Fin N)) (gaussianReal 0 1)
      (β / √N)) atTop (𝓝 (-log 2 - β ^ 2 / 4)) := by
  have h := (tendsto_sk_free_energy_zero_field_of_sq_le_one hβ).neg
  simpa only [edwardsAndersonFreeEnergy_top_eq, div_eq_inv_mul, neg_add'] using h

/-- **The Parisi formula on the complete graph, for all `β`:** the free energy converges to the
negative of the minimum of the Parisi functional of the Sherrington–Kirkpatrick model. -/
theorem tendsto_edwardsAndersonFreeEnergy_top_parisiInfimum (β : ℝ) :
    Tendsto (fun N : ℕ => edwardsAndersonFreeEnergy (⊤ : SimpleGraph (Fin N)) (gaussianReal 0 1)
      (β / √N)) atTop
        (𝓝 (-parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2)) := by
  -- the coefficients of the covariance function `u + v x²`
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ → ℕ → ℝ, ∀ u v p, c u v p = if p = 0 then u else
      if p = 2 then v else 0 := ⟨_, fun _ _ _ => rfl⟩
  have hs (u v : ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ p, f p 0 = 0) :
      HasSum (fun p => f p (c u v p)) (f 0 u + f 2 v) := by
    have h := hasSum_sum_of_ne_finset_zero (f := fun p => f p (c u v p)) (s := {0, 2})
      (L := .unconditional ℕ) fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        rw [hc, ite_eq_right hp.1, ite_eq_right hp.2, hf]
    simpa [hc] using h
  have key := tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tendsto
    (c := c 0 (β ^ 2 / 2)) (cN := fun N => c (-(β ^ 2 / 2 * (N : ℝ)⁻¹)) (β ^ 2 / 2))
    (fun p => by rw [hc]; split_ifs <;> positivity) (by simp [hc])
    (hs 0 (β ^ 2 / 2) (fun p x => p * x) (by simp)).summable
    (fun N => (hs _ _ (fun _ x => x) fun _ => rfl).summable) ?_
    (μ := fun N => Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    (.of_forall fun N => hasGaussianLaw_sk_pair_field N ((√N)⁻¹ * β))
    (.of_forall fun N => integral_sk_pair_field_eq_zero N _)
    ((eventually_gt_atTop 0).mono fun N hN σ τ => ?_)
  · have e1 (x : ℝ) : ∑' p : ℕ, (p : ℝ) * c 0 (β ^ 2 / 2) p * x ^ (p - 1) = β ^ 2 * x := by
      rw [(hs 0 (β ^ 2 / 2) (fun p y => p * y * x ^ (p - 1)) (by simp)).tsum_eq]
      push_cast
      ring
    have e2 (x : ℝ) : ∑' p : ℕ, c 0 (β ^ 2 / 2) p * x ^ p = β ^ 2 / 2 * x ^ 2 := by
      rw [(hs 0 (β ^ 2 / 2) (fun p y => y * x ^ p) (by simp)).tsum_eq]
      ring
    simp only [e1, e2] at key
    simpa only [edwardsAndersonFreeEnergy_top_eq, div_eq_inv_mul] using key.neg
  · have h (N : ℕ) : ∑' p, |c (-(β ^ 2 / 2 * (N : ℝ)⁻¹)) (β ^ 2 / 2) p - c 0 (β ^ 2 / 2) p| =
        β ^ 2 / 2 * (N : ℝ)⁻¹ := by
      have h1 (p : ℕ) : c (-(β ^ 2 / 2 * (N : ℝ)⁻¹)) (β ^ 2 / 2) p - c 0 (β ^ 2 / 2) p =
          c (-(β ^ 2 / 2 * (N : ℝ)⁻¹)) 0 p := by
        simp only [hc]
        split_ifs <;> simp
      simp only [h1]
      rw [(hs _ 0 (fun _ y => |y|) (by simp)).tsum_eq, abs_zero, add_zero, abs_neg]
      exact abs_of_nonneg (by positivity)
    simpa only [h, mul_zero] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (β ^ 2 / 2)
  · rw [integral_sk_pair_field_mul_eq_overlap hN,
      (hs _ _ (fun p y => y * _ ^ p) (by simp)).tsum_eq]
    ring

/-- **The distance to the Sherrington–Kirkpatrick model is at least of the order `1 / z`**
(Marinari, Mourrat and Parisi, after (1.9)). Let `β² ≤ 1`, and let `F` be the limit of the free
energy on the complete graphs. On every finite graph with degrees at most `z`,
`F + β⁴ / (8 z) - β⁶ / (6 z²) ≤ F_G(β / √z)`. -/
theorem add_le_edwardsAndersonFreeEnergy_of_tendsto_top {β : ℝ} (hβ : β ^ 2 ≤ 1) {F : ℝ}
    (hF : Tendsto (fun N : ℕ => edwardsAndersonFreeEnergy (⊤ : SimpleGraph (Fin N))
      (gaussianReal 0 1) (β / √N)) atTop (𝓝 F)) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {z : ℕ}
    (hG : ∀ v, G.degree v ≤ z) :
    F + β ^ 4 / (8 * z) - β ^ 6 / (6 * z ^ 2) ≤
      edwardsAndersonFreeEnergy G (gaussianReal 0 1) (β / √z) := by
  rw [tendsto_nhds_unique hF (tendsto_edwardsAndersonFreeEnergy_top hβ)]
  exact neg_log_two_sub_sq_add_le_edwardsAndersonFreeEnergy hG β

end SpinGlasses
