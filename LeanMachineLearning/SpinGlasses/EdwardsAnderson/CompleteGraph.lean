/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.CompleteGraphEdges
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.ReplicaSymmetricFormula
import TauCeti.MeasureTheory.Constructions.Pi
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
* `SpinGlasses.add_le_edwardsAndersonFreeEnergy_of_tendsto_top`: the lower bound for the difference
  of the two models.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], (1.3), (1.4) and (1.9).
* [M. Aizenman, J. L. Lebowitz, D. Ruelle, *Some rigorous results on the Sherrington-Kirkpatrick
  spin glass model*, Comm. Math. Phys. 112, 1987], for the limit if `β < 1`.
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
  have hmp := TauCeti.measurePreserving_pi_comp_equiv (fun _ => μ)
    (SimpleGraph.ltPairsEquivEdgeSetTop (V := Fin N))
  rw [edwardsAndersonFreeEnergy_def, Fintype.card_fin, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [← SimpleGraph.ltPairsEquivEdgeSetTop.sum_comp, Finset.mul_sum,
    SimpleGraph.intCast_edgeCharacter, SimpleGraph.coe_ltPairsEquivEdgeSetTop, Sym2.map_mk,
    Sym2.mul_mk, mul_left_comm, mul_assoc]

/-- **The limit on the complete graph for `β² ≤ 1`:** the free energy converges to
`-log 2 - β² / 4`. The critical value `β² = 1` is included. -/
theorem tendsto_edwardsAndersonFreeEnergy_top {β : ℝ} (hβ : β ^ 2 ≤ 1) :
    Tendsto (fun N : ℕ => edwardsAndersonFreeEnergy (⊤ : SimpleGraph (Fin N)) (gaussianReal 0 1)
      (β / √N)) atTop (𝓝 (-log 2 - β ^ 2 / 4)) := by
  have h := (tendsto_sk_free_energy_zero_field_of_sq_le_one hβ).neg
  simpa only [edwardsAndersonFreeEnergy_top_eq, div_eq_inv_mul, neg_add'] using h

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
