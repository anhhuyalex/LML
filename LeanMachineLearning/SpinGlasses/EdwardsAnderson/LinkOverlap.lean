/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.ReplicaSymmetryBreaking
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKZeroFieldOverlap
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Combinatorics.SimpleGraph.Degree
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.CompleteGraph
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.CompleteGraphComparison
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.Superadditivity
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.BoxPi
public import LeanMachineLearning.SpinGlasses.EdwardsAnderson.FreeEnergy
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# The link overlap of the Edwards–Anderson model in large dimension

The link overlap of two configurations of spins on a finite graph is the average over the edges
`{v, w}` of `x_v x_w y_v y_w`. Its mean is the average over the edges of `𝔼 ⟨x_v x_w⟩²`. For
Gaussian couplings it determines the derivative of the free energy per vertex in the coupling
strength.

On vertex-transitive graphs of large degree `z`, with the coupling strength `β / √z`, the free
energy is close to the one of the Sherrington–Kirkpatrick model. Both are concave in `β`, so the
derivatives are close as well. Hence the mean link overlap converges to the second moment of the
Parisi measure of the Sherrington–Kirkpatrick model. This number is positive if and only if
`β² > 1`.

The degree tends to infinity in these results. They give no information about a phase transition in
a fixed dimension. A positive link overlap alone is also not a sign of such a transition, since the
link overlap at a fixed coupling strength is positive at every temperature.

## Main definitions

* `SpinGlasses.edwardsAndersonLinkOverlap`: the mean link overlap.

## Main results

* `SpinGlasses.concaveOn_edwardsAndersonFreeEnergy_and_hasDerivAt`: the free energy is concave in
  the coupling strength, and its derivative is given by the mean link overlap.
* `SpinGlasses.tendsto_edwardsAndersonFreeEnergy_of_tendsto_degree`: the free energy converges to
  the Parisi value for all `β` if the degrees tend to infinity.
* `SpinGlasses.tendsto_edwardsAndersonLinkOverlap`: the limit of the mean link overlap.
* `SpinGlasses.exists_pos_forall_le_edwardsAndersonLinkOverlap`: a positive lower bound for
  `β² > 1`.
* `SpinGlasses.exists_forall_abs_edwardsAndersonLinkOverlap_torus_sub_lt`: the limit on tori,
  uniformly in the side lengths.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], for the comparison of the free energies. The results about the link
  overlap are not stated there; they follow by convexity.
* [P. Contucci, C. Giardinà, *Spin-glass stochastic stability: a rigorous proof*, Ann. Henri
  Poincaré 6, 2005], for the link overlap as the covariance of the energy.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open SimpleGraph (edgeCharacter)

namespace SpinGlasses

variable {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]

/-- **The mean link overlap** of the Edwards–Anderson model on the finite graph `G`: the mean, over
the couplings with law `μ` and over two independent configurations `x 0`, `x 1` of the Gibbs measure
at the coupling strength `t`, of `|E|⁻¹ ∑_{e = {v, w}} (x 0 v) (x 0 w) (x 1 v) (x 1 w)`. -/
noncomputable def edwardsAndersonLinkOverlap (G : SimpleGraph V) [Fintype G.edgeSet]
    (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ g : G.edgeSet → ℝ, ∫ x : Fin 2 → V → ℤˣ, (G.edgeFinset.card : ℝ)⁻¹ *
      ∑ e : G.edgeSet, ((edgeCharacter e.val (x 0) : ℤ) : ℝ) * ((edgeCharacter e.val (x 1) : ℤ) : ℝ)
    ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x =>
      ∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))) ∂Measure.pi fun _ => μ

/-- The definition of the mean link overlap. -/
theorem edwardsAndersonLinkOverlap_def (G : SimpleGraph V) [Fintype G.edgeSet] (μ : Measure ℝ)
    (t : ℝ) : edwardsAndersonLinkOverlap G μ t = ∫ g : G.edgeSet → ℝ, ∫ x : Fin 2 → V → ℤˣ,
      (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeSet,
        ((edgeCharacter e.val (x 0) : ℤ) : ℝ) * ((edgeCharacter e.val (x 1) : ℤ) : ℝ)
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x =>
        ∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))) ∂Measure.pi fun _ => μ := by
  rfl

/-- The mean link overlap is the mean over the edges `{v, w}` and over the couplings of the squared
correlation `⟨x v * x w⟩²`. -/
theorem edwardsAndersonLinkOverlap_eq_integral_sq [Finite V] (μ : Measure ℝ) (t : ℝ) :
    edwardsAndersonLinkOverlap G μ t = ∫ g : G.edgeSet → ℝ, (G.edgeFinset.card : ℝ)⁻¹ *
      ∑ e : G.edgeSet, (∫ x, ((edgeCharacter e.val x : ℤ) : ℝ) ∂Measure.count.tilted fun x =>
        ∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))) ^ 2
          ∂Measure.pi fun _ => μ := by
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  beta_reduce
  have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure (V → ℤˣ)))
    (f := fun x => ∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))) .of_finite
  rw [integral_const_mul, integral_finsetSum _ fun _ _ => .of_finite]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [integral_pi_fin_two _ fun a b => ((edgeCharacter e.val a : ℤ) : ℝ) *
    ((edgeCharacter e.val b : ℤ) : ℝ)]
  simp only [integral_const_mul, integral_mul_const, sq]

/-- The link overlap of two configurations is at most `1` in absolute value. -/
private theorem abs_linkOverlap_le (x y : V → ℤˣ) : |(G.edgeFinset.card : ℝ)⁻¹ *
    ∑ e : G.edgeSet, ((edgeCharacter e.val x : ℤ) : ℝ) * ((edgeCharacter e.val y : ℤ) : ℝ)| ≤
      1 := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun e _ => (?_ : _ ≤ (1 : ℝ)))) (by positivity)).trans ?_
  · rw [abs_mul, abs_unit_intCast, abs_unit_intCast, one_mul]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← SimpleGraph.edgeFinset_card]
    exact inv_mul_le_one

/-- The Gibbs average of the link overlap is an integrable function of the couplings. -/
private theorem integrable_integral_linkOverlap [Finite V] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (fun g : G.edgeSet → ℝ => ∫ x : Fin 2 → V → ℤˣ, (G.edgeFinset.card : ℝ)⁻¹ *
      ∑ e : G.edgeSet, ((edgeCharacter e.val (x 0) : ℤ) : ℝ) * ((edgeCharacter e.val (x 1) : ℤ) : ℝ)
    ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x =>
      ∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))) (Measure.pi fun _ => μ) :=
  .of_bound (measurable_integral_pi_count_tilted
    (g := fun (g : G.edgeSet → ℝ) x => ∑ e, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))
    (Θ := fun _ x => (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeSet,
      ((edgeCharacter e.val (x 0) : ℤ) : ℝ) * ((edgeCharacter e.val (x 1) : ℤ) : ℝ))
    (fun _ => by fun_prop) fun _ => measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun _ => abs_integral_pi_count_tilted_le _ fun _ => abs_linkOverlap_le _ _)

/-- The mean link overlap is between `0` and `1`. -/
theorem edwardsAndersonLinkOverlap_mem_Icc [Finite V] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t : ℝ) : edwardsAndersonLinkOverlap G μ t ∈ Icc 0 1 := by
  refine ⟨?_, (le_abs_self _).trans (norm_integral_le_of_ae_norm_le (E := ℝ) (ae_of_all _ fun _ =>
    abs_integral_pi_count_tilted_le _ fun _ => abs_linkOverlap_le _ _))⟩
  rw [edwardsAndersonLinkOverlap_eq_integral_sq]
  positivity

/-- **The free energy and the link overlap.** For Gaussian couplings the free energy per vertex of
every finite graph is concave in the coupling strength `t`, and its derivative is
`-(|E| / |V|) t (1 - Q(t))`, where `Q(t)` is the mean link overlap. -/
theorem concaveOn_edwardsAndersonFreeEnergy_and_hasDerivAt [Fintype V] [DecidableEq V] :
    ConcaveOn ℝ univ (edwardsAndersonFreeEnergy G (gaussianReal 0 1)) ∧
      ∀ t, HasDerivAt (edwardsAndersonFreeEnergy G (gaussianReal 0 1))
        (-(G.edgeFinset.card / Fintype.card V * t *
          (1 - edwardsAndersonLinkOverlap G (gaussianReal 0 1) t))) t := by
  obtain ⟨h1, h2⟩ := convexOn_and_hasDerivAt_integral_log_sum_exp_sum_mul
    (fun (x : V → ℤˣ) (e : G.edgeSet) => ((edgeCharacter e.val x : ℤ) : ℝ)) 0
  simp only [Pi.zero_apply, add_zero] at h1 h2
  refine ⟨(h1.smul (inv_nonneg.2 (Fintype.card V).cast_nonneg)).neg, fun t => ?_⟩
  refine ((h2 t).const_mul (Fintype.card V : ℝ)⁻¹).fun_neg.congr_deriv ?_
  have h3 (g : G.edgeSet → ℝ) : ∫ x : Fin 2 → V → ℤˣ,
      (∑ e : G.edgeSet, ((edgeCharacter e.val (x 0) : ℤ) : ℝ) *
        ((edgeCharacter e.val (x 0) : ℤ) : ℝ) - ∑ e : G.edgeSet,
          ((edgeCharacter e.val (x 0) : ℤ) : ℝ) * ((edgeCharacter e.val (x 1) : ℤ) : ℝ))
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x =>
        ∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))) =
      G.edgeFinset.card * (1 - ∫ x : Fin 2 → V → ℤˣ, (G.edgeFinset.card : ℝ)⁻¹ *
        ∑ e : G.edgeSet, ((edgeCharacter e.val (x 0) : ℤ) : ℝ) *
          ((edgeCharacter e.val (x 1) : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x =>
          ∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))) := by
    have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure (V → ℤˣ)))
      (f := fun x => ∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))) .of_finite
    simp only [Int.cast_units_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← SimpleGraph.edgeFinset_card]
    rw [integral_sub (integrable_const _) .of_finite]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
    rcases eq_or_ne G.edgeFinset.card 0 with h0 | h0
    · have : IsEmpty G.edgeSet :=
        Fintype.card_eq_zero_iff.1 (SimpleGraph.edgeFinset_card.symm.trans h0)
      simp [h0]
    · rw [mul_sub, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 h0), mul_one]
  simp only [h3]
  rw [integral_const_mul, integral_sub (integrable_const _) (integrable_integral_linkOverlap _ t),
    edwardsAndersonLinkOverlap_def]
  simp only [integral_const, probReal_univ, one_smul]
  ring

section Limit

variable {ι : Type*} {l : Filter ι} {W : ι → Type*} [∀ i, Fintype (W i)]
  [∀ i, Nonempty (W i)] {H : ∀ i, SimpleGraph (W i)} [∀ i, Fintype (H i).edgeSet]
  [∀ i, DecidableRel (H i).Adj] {z : ι → ℕ} (hH : ∀ᶠ i in l, (H i).IsVertexTransitive)
  (hd : ∀ᶠ i in l, (H i).IsRegularOfDegree (z i)) (hz : Tendsto z l atTop)

include hH hd hz

/-- **The Parisi formula for graphs of large degree.** Along every family of finite
vertex-transitive graphs whose degrees `z i` tend to infinity, the free energy at the coupling
strength `β / √(z i)` converges to the negative of the minimum of the Parisi functional of the
Sherrington–Kirkpatrick model. -/
theorem tendsto_edwardsAndersonFreeEnergy_of_tendsto_degree [∀ i, DecidableEq (W i)] (β : ℝ) :
    Tendsto (fun i => edwardsAndersonFreeEnergy (H i) (gaussianReal 0 1) (β / √(z i))) l
      (𝓝 (-parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2)) := by
  have hcard : Tendsto (fun i => Fintype.card (W i)) l atTop :=
    tendsto_atTop_mono' l (hd.mono fun i hi => by
      obtain ⟨v⟩ := (inferInstance : Nonempty (W i))
      exact (hi.degree_eq v).symm.le.trans ((H i).degree_lt_card_verts v).le) hz
  have h1 := (tendsto_edwardsAndersonFreeEnergy_top_parisiInfimum β).comp hcard
  have h2 : Tendsto (fun i => (1 + 4 * β ^ 2) * (z i : ℝ) ^ (-(1 / 5) : ℝ)) l (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      (tendsto_natCast_atTop_atTop.comp hz)).const_mul (1 + 4 * β ^ 2)
  have h3 := squeeze_zero_norm' (a := fun i => (1 + 4 * β ^ 2) * (z i : ℝ) ^ (-(1 / 5) : ℝ))
    (f := fun i => edwardsAndersonFreeEnergy (H i) (gaussianReal 0 1) (β / √(z i)) -
      edwardsAndersonFreeEnergy (⊤ : SimpleGraph (Fin (Fintype.card (W i)))) (gaussianReal 0 1)
        (β / √(Fintype.card (W i)))) ?_ h2
  · simpa using h3.add h1
  filter_upwards [hH, hd, hz.eventually_gt_atTop 0] with i hi hdi hzi
  have h := edwardsAndersonFreeEnergy_congr (H := (⊤ : SimpleGraph (W i)))
    (SimpleGraph.Iso.completeGraph (Fintype.equivFin (W i))) (gaussianReal 0 1)
      (β / √(Fintype.card (W i)))
  rw [Real.norm_eq_abs, h]
  exact abs_edwardsAndersonFreeEnergy_sub_top_le_rpow_degree hi hdi hzi β

/-- **The link overlap for graphs of large degree.** Along every family of finite vertex-transitive
graphs whose degrees `z i` tend to infinity, the mean link overlap at the coupling strength
`β / √(z i)` converges to the second moment of every Parisi measure `μ` of the
Sherrington–Kirkpatrick model at the inverse temperature `β ≠ 0`. For `β = 0` every law `μ`
satisfies `hμ`. -/
theorem tendsto_edwardsAndersonLinkOverlap {β : ℝ} (hβ : β ≠ 0) {μ : Measure (Icc (0 : ℝ) 1)}
    [IsProbabilityMeasure μ]
    (hμ : parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) (fun x => β ^ 2 * x)
      (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ =
        parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) :
    Tendsto (fun i => edwardsAndersonLinkOverlap (H i) (gaussianReal 0 1) (β / √(z i))) l
      (𝓝 (∫ x, (x : ℝ) ^ 2 ∂μ)) := by
  classical
  have hg := hasDerivAt_parisiInfimum_sk hμ
  have key := tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (a := β - 1) (b := β + 1) (x := β)
    (f := fun i b => -edwardsAndersonFreeEnergy (H i) (gaussianReal 0 1) (b / √(z i)))
    (d := fun i => β / 2 * (1 - edwardsAndersonLinkOverlap (H i) (gaussianReal 0 1) (β / √(z i))))
    (l := l) ⟨by linarith, by linarith⟩ (.of_forall fun i => ?_) ?_
    (fun b _ => by simpa using
      (tendsto_edwardsAndersonFreeEnergy_of_tendsto_degree hH hd hz b).neg) hg.differentiableAt
  · rw [hg.deriv] at key
    have h := (key.const_mul (2 / β)).const_sub 1
    have hβ' (x : ℝ) : 1 - 2 / β * (β / 2 * (1 - x)) = x := by field_simp; ring
    simpa only [hβ'] using h
  · have h := concaveOn_edwardsAndersonFreeEnergy_and_hasDerivAt (G := H i)
    have h2 := h.1.neg.comp_linearMap ((√(z i))⁻¹ • LinearMap.id)
    refine (h2.subset (subset_univ _) (convex_Ioo _ _)).congr fun b _ => ?_
    simp [div_eq_inv_mul]
  · filter_upwards [hd, hz.eventually_gt_atTop 0] with i hdi hzi
    have h := ((concaveOn_edwardsAndersonFreeEnergy_and_hasDerivAt (G := H i)).2
      (β / √(z i))).comp β ((hasDerivAt_id β).div_const (√(z i)))
    refine h.fun_neg.congr_deriv ?_
    have h1 : (2 * (H i).edgeFinset.card : ℝ) = Fintype.card (W i) * z i := by
      have h := hdi.two_mul_card_edgeFinset
      rw [← Nat.cast_mul, ← h]
      push_cast
      congr!
    have h2 : (0 : ℝ) < Fintype.card (W i) := by positivity
    have h3 : (0 : ℝ) < z i := by exact_mod_cast hzi
    have h4 : ((H i).edgeFinset.card : ℝ) / Fintype.card (W i) = z i / 2 := by
      field_simp
      linarith
    have h5 : √(z i : ℝ) ^ 2 = z i := Real.sq_sqrt h3.le
    have h6 : √(z i : ℝ) ≠ 0 := by positivity
    rw [h4]
    field_simp
    rw [h5]

end Limit

/-- The convergence of the mean link overlap is uniform: for every `ε > 0` there is a degree `z₀`
such that the distance to the second moment of the Parisi measure `μ` is less than `ε` on every
finite vertex-transitive graph of degree `z ≥ z₀`. -/
theorem exists_forall_abs_edwardsAndersonLinkOverlap_sub_lt.{u} {β : ℝ} (hβ : β ≠ 0)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) (fun x => β ^ 2 * x)
      (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ =
        parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2)
    {ε : ℝ} (hε : 0 < ε) : ∃ z₀ : ℕ, ∀ z ≥ z₀, ∀ (V : Type u) [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj],
        G.IsVertexTransitive → G.IsRegularOfDegree z →
          |edwardsAndersonLinkOverlap G (gaussianReal 0 1) (β / √z) - ∫ x, (x : ℝ) ^ 2 ∂μ| < ε := by
  by_contra! hcon
  choose z hz V i₁ i₂ G i₃ i₄ hG hd hle using hcon
  have h := tendsto_edwardsAndersonLinkOverlap (l := atTop) (.of_forall hG) (.of_forall hd)
    (tendsto_atTop_mono hz tendsto_id) hβ hμ
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 h ε hε).exists
  exact (hle n).not_gt hn

/-- **Positive link overlap in large dimension at low temperature.** If `β² > 1`, then there are
`c > 0` and `z₀` such that the mean link overlap at the coupling strength `β / √z` is at least `c`
on every finite vertex-transitive graph of degree `z ≥ z₀`. -/
theorem exists_pos_forall_le_edwardsAndersonLinkOverlap.{u} {β : ℝ} (hβ : 1 < β ^ 2) :
    ∃ c > 0, ∃ z₀ : ℕ, ∀ z ≥ z₀, ∀ (V : Type u) [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj], G.IsVertexTransitive →
        G.IsRegularOfDegree z → c ≤ edwardsAndersonLinkOverlap G (gaussianReal 0 1) (β / √z) := by
  have hβ0 : β ≠ 0 := by rintro rfl; norm_num at hβ
  obtain ⟨μ, hμ⟩ := (isLeast_parisiInfimum_sk β).1
  have hpos := (integral_sq_pos_iff_of_parisiFunctionalOfLaw_sk_eq hβ0 hμ).2 hβ
  obtain ⟨z₀, h⟩ := exists_forall_abs_edwardsAndersonLinkOverlap_sub_lt.{u} hβ0 hμ (half_pos hpos)
  refine ⟨_, half_pos hpos, z₀, fun z hz V _ _ G _ _ hG hd => ?_⟩
  linarith [(abs_lt.1 (h z hz V G hG hd)).1]

/-- **The link overlap on tori of large dimension.** For every `ε > 0` there is a dimension `D₀`
such that, for `D ≥ D₀`, the mean link overlap on every torus with side lengths `L i ≥ 3`, at the
coupling strength `β / √(2 D)`, is within `ε` of the second moment of the Parisi measure `μ`. The
number `D₀` does not depend on the side lengths. -/
theorem exists_forall_abs_edwardsAndersonLinkOverlap_torus_sub_lt {β : ℝ} (hβ : β ≠ 0)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) (fun x => β ^ 2 * x)
      (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ =
        parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2)
    {ε : ℝ} (hε : 0 < ε) : ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ L : Fin D → ℕ, (∀ i, 3 ≤ L i) →
      ∀ [Fintype (SimpleGraph.boxPi fun i => SimpleGraph.cycleGraph (L i)).edgeSet],
        |edwardsAndersonLinkOverlap (SimpleGraph.boxPi fun i => SimpleGraph.cycleGraph (L i))
          (gaussianReal 0 1) (β / √(2 * D)) - ∫ x, (x : ℝ) ^ 2 ∂μ| < ε := by
  classical
  obtain ⟨z₀, h⟩ := exists_forall_abs_edwardsAndersonLinkOverlap_sub_lt hβ hμ hε
  refine ⟨z₀, fun D hD L hL _ => ?_⟩
  have (i : Fin D) : NeZero (L i) := ⟨by have := hL i; omega⟩
  have h1 := h (D * 2) (by omega) _ (SimpleGraph.boxPi fun i => SimpleGraph.cycleGraph (L i))
    (SimpleGraph.isVertexTransitive_boxPi fun i => TauCeti.isVertexTransitive_cycleGraph (L i))
    (by simpa using SimpleGraph.isRegularOfDegree_boxPi fun i =>
      SimpleGraph.isRegularOfDegree_cycleGraph (hL i))
  rwa [Nat.cast_mul, Nat.cast_ofNat, mul_comm (D : ℝ)] at h1

end SpinGlasses
