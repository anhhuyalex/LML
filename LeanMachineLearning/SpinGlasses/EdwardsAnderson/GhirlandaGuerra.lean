/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.GhirlandaGuerraAverage
import TauCeti.Algebra.Ring.Int.Units
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Ghirlanda–Guerra identities for the link overlap

On a finite graph with the edges `E`, the energy `∑ e, g e * x_v x_w` of the Edwards–Anderson model
with standard Gaussian couplings is a Gaussian field with the variance `|E|`, and its normalized
covariance is the link overlap. So the Ghirlanda–Guerra identities hold for the link overlap on
average over the coupling strength, up to an error of the order `|E| ^ (-1 / 4)`. This is true for
every finite graph, and also if a fixed function is added to the energy, for example an external
field.

The identities relate the joint law of the overlaps of several replicas to the law of one overlap.
They do not say whether the overlap is random.

## Main results

* `SpinGlasses.intervalIntegral_abs_linkOverlap_defect_le`: the bound on a finite graph.
* `SpinGlasses.tendsto_intervalIntegral_abs_linkOverlap_defect`: the limit for graphs whose number
  of edges tends to infinity.

## References

* [P. Contucci and C. Giardinà, *The Ghirlanda–Guerra identities*, J. Stat. Phys. 126 (2007),
  arXiv:math-ph/0505055], Theorem 1, for the limit without a rate.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open SimpleGraph (edgeCharacter)

namespace SpinGlasses

variable {V R : Type*} [Fintype R] [DecidableEq R]

/-- The energy of the Edwards–Anderson model as a multiple of a linear form of the couplings. -/
private theorem sum_mul_mul_edgeCharacter_eq (G : SimpleGraph V) [Fintype G.edgeSet] (t : ℝ)
    (g : G.edgeSet → ℝ) (x : V → ℤˣ) :
    ∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)) =
      t * ((fun e : G.edgeSet => ((edgeCharacter e.val x : ℤ) : ℝ)) ⬝ᵥ g) := by
  rw [dotProduct, mul_sum]
  exact sum_congr rfl fun e _ => by ring

/-- The link overlap is the normalized covariance of the energy. -/
private theorem card_mul_linkOverlap_eq_integral (G : SimpleGraph V) [Fintype G.edgeSet]
    (x y : V → ℤˣ) :
    (G.edgeFinset.card : ℝ) * ((G.edgeFinset.card : ℝ)⁻¹ *
      ∑ e : G.edgeSet, ((edgeCharacter e.val x : ℤ) : ℝ) * ((edgeCharacter e.val y : ℤ) : ℝ)) =
    ∫ g, ((fun e : G.edgeSet => ((edgeCharacter e.val x : ℤ) : ℝ)) ⬝ᵥ g) *
      ((fun e : G.edgeSet => ((edgeCharacter e.val y : ℤ) : ℝ)) ⬝ᵥ g)
      ∂(Measure.pi fun _ => gaussianReal 0 1) := by
  rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal, dotProduct, G.edgeFinset_card]
  rcases isEmpty_or_nonempty G.edgeSet with hG | hG
  · simp
  · exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) _

/-- The link overlap of a configuration with itself is `1` if the graph has an edge. -/
private theorem linkOverlap_self (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : 0 < G.edgeFinset.card) (x : V → ℤˣ) : (G.edgeFinset.card : ℝ)⁻¹ *
      ∑ e : G.edgeSet, ((edgeCharacter e.val x : ℤ) : ℝ) * ((edgeCharacter e.val x : ℤ) : ℝ) =
        1 := by
  simp only [Int.cast_units_mul_self, sum_const, card_univ, nsmul_one, ← G.edgeFinset_card]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 hG.ne')

/-- **The Ghirlanda–Guerra identities for the link overlap** on a finite graph. Let `C x y` be the
average over the edges `{v, w}` of `x_v x_w y_v y_w`, and let `S t g` be the Gibbs measure of the
Edwards–Anderson model with the couplings `t g` and with a fixed function `h` added to the energy.
For a function `|Φ| ≤ 1` of `n = |R|` replicas, the defect
`𝔼⟨Φ (∑_{r ≠ r₀} C(x^{r₀}, xʳ) - n C(x^{r₀}, x^{n+1}))⟩ + 𝔼⟨Φ⟩ 𝔼⟨C(x¹, x²)⟩`, integrated in
absolute value over `t ∈ [0, b]`, is at most `(20 n + 80 √(b √|E|)) / √|E|`. -/
theorem intervalIntegral_abs_linkOverlap_defect_le [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (h : (V → ℤˣ) → ℝ) {C : (V → ℤˣ) → (V → ℤˣ) → ℝ}
    (hC : ∀ x y, C x y = (G.edgeFinset.card : ℝ)⁻¹ *
      ∑ e : G.edgeSet, ((edgeCharacter e.val x : ℤ) : ℝ) * ((edgeCharacter e.val y : ℤ) : ℝ))
    {S : ℝ → (G.edgeSet → ℝ) → Measure (V → ℤˣ)} (hS : ∀ t g, S t g = Measure.count.tilted fun x =>
      h x + ∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))
    (r₀ : R) {Φ : (R → V → ℤˣ) → ℝ} (hΦ : ∀ x, |Φ x| ≤ 1) {b : ℝ} (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, |(∫ g, ∫ x, Φ (fun r => x (some r)) *
          (∑ r ∈ univ.erase r₀, C (x (some r₀)) (x (some r)) -
            Fintype.card R * C (x (some r₀)) (x none)) ∂(Measure.pi fun _ : Option R => S t g)
              ∂(Measure.pi fun _ => gaussianReal 0 1)) +
        (∫ g, ∫ x, Φ x ∂(Measure.pi fun _ : R => S t g) ∂(Measure.pi fun _ => gaussianReal 0 1)) *
        ∫ g, ∫ x, C (x 0) (x 1) ∂(Measure.pi fun _ : Fin 2 => S t g)
          ∂(Measure.pi fun _ => gaussianReal 0 1)| ≤
      (20 * Fintype.card R + 80 * √(b * √G.edgeFinset.card)) / √G.edgeFinset.card := by
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with hG | hG
  · refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
    simp [hC, hG]
  exact intervalIntegral_abs_gibbs_replica_defect_le_of_variance
    (hasGaussianLaw_dotProduct_family _) (fun x => integral_dotProduct_pi_gaussianReal _)
    (Nat.cast_pos.2 hG) (fun x y => by rw [hC, card_mul_linkOverlap_eq_integral])
    (fun x => by rw [hC, linkOverlap_self G hG])
    (h := h) (fun t g => by simp only [hS, sum_mul_mul_edgeCharacter_eq]) r₀ hΦ hb

/-- **The Ghirlanda–Guerra identities for the link overlap in the limit.** Along every family of
finite graphs whose numbers of edges tend to infinity, the defect of
`intervalIntegral_abs_linkOverlap_defect_le`, integrated in absolute value over `t ∈ [0, b]`, tends
to `0`. The function `h i` that is added to the energy and the function `|Φ i| ≤ 1` of the replicas
can depend on the graph. -/
theorem tendsto_intervalIntegral_abs_linkOverlap_defect {ι : Type*} {l : Filter ι} {W : ι → Type*}
    [∀ i, Finite (W i)] {H : ∀ i, SimpleGraph (W i)} [∀ i, Fintype (H i).edgeSet]
    (hH : Tendsto (fun i => (H i).edgeFinset.card) l atTop) (h : ∀ i, (W i → ℤˣ) → ℝ)
    {C : ∀ i, (W i → ℤˣ) → (W i → ℤˣ) → ℝ}
    (hC : ∀ i x y, C i x y = ((H i).edgeFinset.card : ℝ)⁻¹ * ∑ e : (H i).edgeSet,
      ((edgeCharacter e.val x : ℤ) : ℝ) * ((edgeCharacter e.val y : ℤ) : ℝ))
    {S : ∀ i, ℝ → ((H i).edgeSet → ℝ) → Measure (W i → ℤˣ)}
    (hS : ∀ i t g, S i t g = Measure.count.tilted fun x =>
      h i x + ∑ e : (H i).edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))
    (r₀ : R) {Φ : ∀ i, (R → W i → ℤˣ) → ℝ} (hΦ : ∀ i x, |Φ i x| ≤ 1) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun i => ∫ t in (0 : ℝ)..b, |(∫ g, ∫ x, Φ i (fun r => x (some r)) *
          (∑ r ∈ univ.erase r₀, C i (x (some r₀)) (x (some r)) -
            Fintype.card R * C i (x (some r₀)) (x none)) ∂(Measure.pi fun _ : Option R => S i t g)
              ∂(Measure.pi fun _ => gaussianReal 0 1)) +
        (∫ g, ∫ x, Φ i x ∂(Measure.pi fun _ : R => S i t g)
          ∂(Measure.pi fun _ => gaussianReal 0 1)) *
        ∫ g, ∫ x, C i (x 0) (x 1) ∂(Measure.pi fun _ : Fin 2 => S i t g)
          ∂(Measure.pi fun _ => gaussianReal 0 1)|) l (𝓝 0) := by
  refine tendsto_intervalIntegral_abs_gibbs_replica_defect (tendsto_natCast_atTop_atTop.comp hH)
    (.of_forall fun i => hasGaussianLaw_dotProduct_family _)
    (.of_forall fun i x => integral_dotProduct_pi_gaussianReal _)
    (.of_forall fun i x y => by rw [hC, Function.comp_apply, card_mul_linkOverlap_eq_integral]) ?_
    (h := h) (fun i t g => by simp only [hS, sum_mul_mul_edgeCharacter_eq]) r₀ hΦ hb
  filter_upwards [hH.eventually_gt_atTop 0] with i hi x
  rw [hC, linkOverlap_self (H i) hi]

end SpinGlasses
