/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Probability.Concentration.SelfControlledVarianceProxy
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGammaMap
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Upper tails of increasing functions of a random graph

Let `F` be an increasing function of a graph. In the binomial random graph `G(V, p)`, resampling a
pair of vertices lowers `F` only if the pair is an edge and is not an edge any more afterwards. So
the sum of the mean squared drops is at most `1 - p` times the sum of the squared changes of `F`
under the deletion of one edge.

If the sum of these squared changes is at most `A W` for an increasing function `W ≥ 0` of the
graph, and the one of `W` itself is at most `C W`, then `F - E F` has a sub-gamma upper tail with
the variance factor `(1 - p) A E W` and the scale `(1 - p) √(A C)`.

## Main results

* `SimpleGraph.hasSubgammaMGF_sub_integral_binomialRandom_of_deleteEdges_le`

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Example 6.30. The book treats the number of triangles; the general statement and the
  factor `1 - p` are not in the book.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Function
open scoped SimpleGraph NNReal ENNReal

namespace SimpleGraph

variable {V : Type*} {p : I}

/-- If a pair of vertices is absent after resampling, then the graph has lost at most this edge. -/
private theorem fromEdgeSet_update_false [DecidableEq (Sym2 V)] (ω : Sym2 V → Prop) (e : Sym2 V) :
    fromEdgeSet {a | update ω e False a} = (fromEdgeSet {a | ω a}).deleteEdges {e} := by
  ext u v
  rcases eq_or_ne s(u, v) e with h | h <;> simp [h]

/-- If a pair of vertices is present after resampling, then the graph has lost no edge. -/
private theorem le_fromEdgeSet_update [DecidableEq (Sym2 V)] (ω : Sym2 V → Prop) (e : Sym2 V) :
    fromEdgeSet {a | ω a} ≤ fromEdgeSet {a | update ω e (¬e.IsDiag) a} := by
  intro u v huv
  rw [fromEdgeSet_adj] at huv ⊢
  rcases eq_or_ne s(u, v) e with h | h
  · subst h
    simpa using huv.2
  · simpa [h] using huv

/-- The sum of the mean squared drops of an increasing function of `G(V, p)` under the resampling of
one pair of vertices is at most `1 - p` times the sum of the squared changes under the deletion of
one edge. -/
private theorem sum_lintegral_sq_max_le [Fintype V] [DecidableEq (Sym2 V)]
    {F W : SimpleGraph V → ℝ} {A : ℝ≥0} (hF : Monotone F)
    (hFW : ∀ G, ∑ e : Sym2 V, (F G - F (G.deleteEdges {e})) ^ 2 ≤ A * W G) (ω : Sym2 V → Prop) :
    ∑ e, ∫⁻ y, ENNReal.ofReal (max (F (fromEdgeSet {a | ω a}) -
      F (fromEdgeSet {a | update ω e y a})) 0 ^ 2) ∂Ber(¬e.IsDiag, False, p) ≤
      ENNReal.ofReal ((unitInterval.toNNReal (σ p) * A : ℝ≥0) * W (fromEdgeSet {a | ω a})) := by
  have h (e : Sym2 V) : ∫⁻ y, ENNReal.ofReal (max (F (fromEdgeSet {a | ω a}) -
      F (fromEdgeSet {a | update ω e y a})) 0 ^ 2) ∂Ber(¬e.IsDiag, False, p) =
      unitInterval.toNNReal (σ p) * ENNReal.ofReal ((F (fromEdgeSet {a | ω a}) -
        F ((fromEdgeSet {a | ω a}).deleteEdges {e})) ^ 2) := by
    rw [TauCeti.Probability.lintegral_bernoulliMeasure,
      max_eq_right (sub_nonpos.2 (hF (le_fromEdgeSet_update ω e))), fromEdgeSet_update_false,
      max_eq_left (sub_nonneg.2 (hF (deleteEdges_le {e})))]
    simp [ENNReal.smul_def]
  rw [Finset.sum_congr rfl fun e _ ↦ h e, ← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ sq_nonneg _]
  simp only [NNReal.coe_mul, mul_assoc, ENNReal.ofReal_mul NNReal.zero_le_coe,
    ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_coe_nnreal (p := A), ← ENNReal.ofReal_mul NNReal.zero_le_coe]
  gcongr
  exact hFW _

/-- **The upper tail of an increasing function of a random graph.** Let `F` and `W ≥ 0` be
increasing functions of a graph. Let the sum of the squared changes of `F` under the deletion of
one edge be at most `A W`, and let the one of `W` be at most `C W`. Then `F - E F` is sub-gamma
under `G(V, p)` with the variance factor `(1 - p) A E W` and the scale `(1 - p) √(A C)`. -/
theorem hasSubgammaMGF_sub_integral_binomialRandom_of_deleteEdges_le [Fintype V]
    {F W : SimpleGraph V → ℝ} {A C : ℝ≥0} (hF : Monotone F) (hW : Monotone W) (hW0 : 0 ≤ W)
    (hFW : ∀ G, ∑ e : Sym2 V, (F G - F (G.deleteEdges {e})) ^ 2 ≤ A * W G)
    (hWW : ∀ G, ∑ e : Sym2 V, (W G - W (G.deleteEdges {e})) ^ 2 ≤ C * W G) :
    TauCeti.HasSubgammaMGF (fun G ↦ F G - ∫ H, F H ∂G(V, p))
      (unitInterval.toNNReal (σ p) * A * (∫ G, W G ∂G(V, p)).toNNReal)
      (unitInterval.toNNReal (σ p) * NNReal.sqrt (A * C)) G(V, p) := by
  classical
  set q := unitInterval.toNNReal (σ p)
  set Φ : (Sym2 V → Prop) → SimpleGraph V := fun ω ↦ fromEdgeSet {e | ω e}
  have hΦ : Measurable Φ := measurable_of_finite _
  have hsc : q * NNReal.sqrt (A * C) = NNReal.sqrt (q * A * (q * C)) := by
    rw [mul_mul_mul_comm, NNReal.sqrt_mul (q * q), NNReal.sqrt_mul_self]
  have hlaw : G(V, p) = (Measure.pi fun e : Sym2 V ↦ Ber(¬e.IsDiag, False, p)).map Φ := by
    rw [binomialRandom_eq_map_infinitePi, Measure.infinitePi_eq_pi]
  rw [hsc, hlaw, TauCeti.hasSubgammaMGF_map hΦ.aemeasurable (measurable_of_finite _).aemeasurable]
  rw [integral_map hΦ.aemeasurable (measurable_of_finite F).aestronglyMeasurable,
    integral_map hΦ.aemeasurable (measurable_of_finite W).aestronglyMeasurable]
  exact hasSubgammaMGF_sub_integral_pi_of_drop_le_mul_selfControlled (f := F ∘ Φ) (W := W ∘ Φ)
    (measurable_of_finite _) (measurable_of_finite _) .of_finite (ae_of_all _ fun ω ↦ hW0 _)
    (ae_of_all _ (sum_lintegral_sq_max_le hF hFW)) (ae_of_all _ (sum_lintegral_sq_max_le hW hWW))

end SimpleGraph
