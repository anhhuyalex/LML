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

variable {V R : Type*} [Finite V] [Fintype R] [DecidableEq R]

/-- **The Ghirlanda–Guerra identities for the link overlap** on a finite graph. Let `C x y` be the
average over the edges `{v, w}` of `x_v x_w y_v y_w`, and let `S t g` be the Gibbs measure of the
Edwards–Anderson model with the couplings `t g` and with a fixed function `h` added to the energy.
For a function `|Φ| ≤ 1` of `n = |R|` replicas, the defect
`𝔼⟨Φ (∑_{r ≠ r₀} C(x^{r₀}, xʳ) - n C(x^{r₀}, x^{n+1}))⟩ + 𝔼⟨Φ⟩ 𝔼⟨C(x¹, x²)⟩`, integrated in
absolute value over `t ∈ [0, b]`, is at most `(20 n + 80 √(b √|E|)) / √|E|`. -/
theorem intervalIntegral_abs_linkOverlap_defect_le (G : SimpleGraph V) [Fintype G.edgeSet]
    (h : (V → ℤˣ) → ℝ) {C : (V → ℤˣ) → (V → ℤˣ) → ℝ}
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
  rcases isEmpty_or_nonempty G.edgeSet with hG | hG
  · have hC0 (x y : V → ℤˣ) : C x y = 0 := by rw [hC, univ_eq_empty, sum_empty, mul_zero]
    refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
    simp [hC0]
  let c : (V → ℤˣ) → G.edgeSet → ℝ := fun x e => ((edgeCharacter e.val x : ℤ) : ℝ)
  have hE : (0 : ℝ) < G.edgeFinset.card := by
    rw [G.edgeFinset_card]
    exact_mod_cast Fintype.card_pos
  have hcov (x y : V → ℤˣ) : (G.edgeFinset.card : ℝ) * C x y = c x ⬝ᵥ c y := by
    rw [hC, mul_inv_cancel_left₀ hE.ne', dotProduct]
  refine intervalIntegral_abs_gibbs_replica_defect_le_of_variance (g := fun x g => c x ⬝ᵥ g)
    (hasGaussianLaw_dotProduct_family c) (fun x => integral_dotProduct_pi_gaussianReal (c x)) hE
    (fun x y => (hcov x y).trans (integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _).symm)
    (fun x => ?_) (h := h) (fun t g => ?_) r₀ hΦ hb
  · refine mul_left_cancel₀ hE.ne' ?_
    rw [hcov, mul_one, G.edgeFinset_card, dotProduct]
    simp only [c, Int.cast_units_mul_self, sum_const, card_univ, nsmul_one]
  · rw [hS]
    refine congrArg _ (funext fun x => congrArg _ ?_)
    rw [dotProduct, mul_sum]
    exact sum_congr rfl fun e _ => by ring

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
  have hsqrt : Tendsto (fun i => √((H i).edgeFinset.card : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hH)
  have hlim : Tendsto (fun x : ℝ => 20 * Fintype.card R * x⁻¹ + 80 * √b * (√x)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (20 * (Fintype.card R : ℝ))).add
      ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (80 * √b))
  refine squeeze_zero' (.of_forall fun i => intervalIntegral.integral_nonneg hb fun t _ =>
    abs_nonneg _) ?_ (hlim.comp hsqrt)
  filter_upwards [hH.eventually_gt_atTop 0] with i hi
  refine (intervalIntegral_abs_linkOverlap_defect_le (H i) (h i) (hC i) (hS i) r₀ (hΦ i)
    hb).trans_eq ?_
  have hx : 0 < √((H i).edgeFinset.card : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hi)
  have hx2 := Real.mul_self_sqrt hx.le
  have hx3 := Real.sqrt_pos.2 hx
  rw [Function.comp_apply, Real.sqrt_mul hb, add_div, div_eq_mul_inv]
  refine congrArg _ ?_
  rw [← div_eq_mul_inv, div_eq_div_iff hx.ne' hx3.ne']
  linear_combination 80 * √b * hx2

end SpinGlasses
