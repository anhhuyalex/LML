/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.Optimization.Renormalization.RGFlow.Metric
import LeanMachineLearning.Optimization.Renormalization.NearlyGaussian
public import TauCeti.MeasureTheory.Integral.PosSemidef
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
public import LeanMachineLearning.Optimization.Renormalization.Quartic

/-!
# The four-point vertex and the nearly-Gaussian action match

The equation numbers refer to Roberts--Yaida, arXiv 2106.10165v2.

* `RGFlow.fourPointVertex`: the width times the covariance of two entries of the stochastic metric.
* `RGFlow.integral_mul_nextLayerLaw`: the two-point correlator of one output neuron is the mean
  metric, (4.73) for equal neurons.
* `RGFlow.jointCumulant_four_nextLayerLaw`: the connected four-point correlator of one output neuron
  is the sum of the vertex over the three pairings of the samples, divided by the width, (4.77) for
  equal neurons.
* `RGFlow.QuarticCouplingOfLayer`: the even coupling with these correlators as coefficients, and the
  response formulas of `Quartic.lean` for the Gaussian law that is deformed by it.

The two correlator formulas are exact at every width. The response formulas are about a deformed
Gaussian law and do not describe the law of the layer.

See `LML/blueprint/src/chapters/renormalization.tex`, Chapter "RG flow of preactivations",
Section "The four-point vertex and the nearly-Gaussian action match".
-/

@[expose] public section

noncomputable section

open Finpartition (wick_four wick_pair)
open MeasureTheory ProbabilityTheory Filter NeuralNetwork Renormalization
open scoped ENNReal NNReal

namespace RGFlow

universe uA uI

variable {A : Type uA} {ι : Type uI} [Fintype ι] [Fintype A] [DecidableEq A]

/-- The four-point vertex `V^{(ℓ+1)}`: `n_ℓ` times the covariance of two entries of the
stochastic metric, i.e. the second joint cumulant of `stochasticMetric _ _ · a₁ a₂` and
`stochasticMetric _ _ · a₃ a₄` under the previous layer's law `ν`.

Using `ProbabilityTheory.jointCumulant` rather than a bespoke covariance definition means every
symmetry, bilinearity, and vanishing-under-independence lemma already proved for `jointCumulant`
transfers to `fourPointVertex` for free.

Source: `eq:vertex-in-terms-of-metric-fluctuation`, specialized at `ℓ+1=2` to
`eq:second-layer-metric-fluctuation-two-point-function`. -/
def fourPointVertex (ν : Measure (A → ι → ℝ)) (n : ℕ) (p : InitHyperparams) (σ : ℝ → ℝ)
    (a₁ a₂ a₃ a₄ : A) : ℝ :=
  (n : ℝ) * jointCumulant ν
    ![fun z => stochasticMetric p σ z a₁ a₂, fun z => stochasticMetric p σ z a₃ a₄]

omit [Fintype A] [DecidableEq A] in
/-- The four-point vertex is symmetric in its first pair of samples. -/
theorem fourPointVertex_swap_left (ν : Measure (A → ι → ℝ)) (n : ℕ) (p : InitHyperparams)
    (σ : ℝ → ℝ) (a₁ a₂ a₃ a₄ : A) :
    fourPointVertex ν n p σ a₂ a₁ a₃ a₄ = fourPointVertex ν n p σ a₁ a₂ a₃ a₄ := by
  simp [fourPointVertex, mul_comm]

omit [Fintype A] [DecidableEq A] in
/-- The four-point vertex is symmetric in its second pair of samples. -/
theorem fourPointVertex_swap_right (ν : Measure (A → ι → ℝ)) (n : ℕ) (p : InitHyperparams)
    (σ : ℝ → ℝ) (a₁ a₂ a₃ a₄ : A) :
    fourPointVertex ν n p σ a₁ a₂ a₄ a₃ = fourPointVertex ν n p σ a₁ a₂ a₃ a₄ := by
  simp [fourPointVertex, mul_comm]

omit [Fintype A] [DecidableEq A] in
/-- The four-point vertex is symmetric under the exchange of its two pairs of samples. -/
theorem fourPointVertex_swap_pairs (ν : Measure (A → ι → ℝ)) (n : ℕ) (p : InitHyperparams)
    (σ : ℝ → ℝ) (a₁ a₂ a₃ a₄ : A) :
    fourPointVertex ν n p σ a₃ a₄ a₁ a₂ = fourPointVertex ν n p σ a₁ a₂ a₃ a₄ := by
  simp [fourPointVertex, jointCumulant_two, mul_comm]

/-- **The four-point vertex is not symmetric under all permutations of its samples.** For one
neuron with the identity as activation, the weight variance `1` and no bias, let the batch of two
samples be `(1, 0)` or `(0, 1)` with probability `1 / 2`. Then `V_(00)(11) = -1 / 4` and
`V_(01)(01) = 0`. -/
theorem exists_fourPointVertex_perm_ne :
    ∃ (ν : Measure (Fin 2 → Unit → ℝ)) (p : InitHyperparams), IsProbabilityMeasure ν ∧
      fourPointVertex ν 1 p id 0 0 1 1 ≠ fourPointVertex ν 1 p id 0 1 0 1 := by
  let x : Fin 2 → Fin 2 → Unit → ℝ := fun k a _ => if a = k then 1 else 0
  let ν : Measure (Fin 2 → Unit → ℝ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (x 0) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (x 1)
  have hν (f : (Fin 2 → Unit → ℝ) → ℝ) : ∫ z, f z ∂ν = 2⁻¹ * f (x 0) + 2⁻¹ * f (x 1) := by
    rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
      ((integrable_dirac eNorm_lt_top).smul_measure (by simp))]
    simp only [integral_smul_measure, integral_dirac]
    simp
  refine ⟨ν, ⟨0, 1⟩, ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩, ?_⟩
  simp [fourPointVertex, jointCumulant_two, hν, x, scaledWeightVariance]

omit [Fintype A] [DecidableEq A] in
/-- An entry of the stochastic metric is at most the sum of the two diagonal entries. -/
theorem abs_stochasticMetric_le (p : InitHyperparams) (σ : ℝ → ℝ) (z : A → ι → ℝ) (a b : A) :
    |stochasticMetric p σ z a b| ≤ stochasticMetric p σ z a a + stochasticMetric p σ z b b := by
  have hc : (0 : ℝ) ≤ scaledWeightVariance p ι := NNReal.coe_nonneg _
  have hb : (0 : ℝ) ≤ p.biasVariance := NNReal.coe_nonneg _
  simp only [stochasticMetric_apply]
  refine abs_le.2 ⟨?_, ?_⟩
  · have h : 0 ≤ ∑ i, (σ (z a i) * σ (z b i) + (σ (z a i) * σ (z a i) + σ (z b i) * σ (z b i))) :=
      Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (σ (z a i) + σ (z b i))]
    simp only [Finset.sum_add_distrib] at h
    nlinarith [mul_nonneg hc h]
  · have h : 0 ≤ ∑ i, ((σ (z a i) * σ (z a i) + σ (z b i) * σ (z b i)) - σ (z a i) * σ (z b i)) :=
      Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (σ (z a i) - σ (z b i))]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
    nlinarith [mul_nonneg hc h]

omit [Fintype A] [DecidableEq A] in
/-- If two diagonal entries of the stochastic metric are square integrable, then so is the entry of
the two samples. -/
theorem memLp_two_stochasticMetric {ν : Measure (A → ι → ℝ)} {p : InitHyperparams} {σ : ℝ → ℝ}
    (hσ : Measurable σ) {a b : A} (ha : MemLp (fun z => stochasticMetric p σ z a a) 2 ν)
    (hb : MemLp (fun z => stochasticMetric p σ z b b) 2 ν) :
    MemLp (fun z => stochasticMetric p σ z a b) 2 ν :=
  (ha.add hb).mono (measurable_stochasticMetric p hσ).eval_matrix.aestronglyMeasurable
    (ae_of_all _ fun z => (abs_stochasticMetric_le p σ z a b).trans (le_abs_self _))

omit [Fintype A] [DecidableEq A] in
/-- If the activation is bounded by a polynomial and the preactivations of the previous layer have
finite moments of all orders, for example because each of them is Gaussian, then all entries of the
stochastic metric are square integrable. -/
theorem memLp_two_stochasticMetric_of_abs_le {ν : Measure (A → ι → ℝ)} [IsFiniteMeasure ν]
    {p : InitHyperparams} {σ : ℝ → ℝ} (hσ : Measurable σ) {C : ℝ} {k : ℕ}
    (hC : ∀ x, |σ x| ≤ C * (1 + |x|) ^ k)
    (hν : ∀ a i, ∀ q : ℕ, MemLp (fun z : A → ι → ℝ => z a i) q ν) (a b : A) :
    MemLp (fun z => stochasticMetric p σ z a b) 2 ν := by
  have hm (a : A) (i : ι) : Measurable fun z : A → ι → ℝ => σ (z a i) :=
    hσ.comp ((measurable_pi_apply i).comp (measurable_pi_apply a))
  have hsq (a : A) (i : ι) : MemLp (fun z : A → ι → ℝ => σ (z a i) * σ (z a i)) 2 ν := by
    refine (memLp_two_iff_integrable_sq ((hm a i).mul (hm a i)).aestronglyMeasurable).2
      (integrable_of_norm_le_one_add_norm_pow (hν a i (k * 4)) (C := C ^ 4)
        (((hm a i).mul (hm a i)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_))
    calc ‖(σ (z a i) * σ (z a i)) ^ 2‖ = |σ (z a i)| ^ 4 := by
          rw [Real.norm_eq_abs, abs_pow, abs_mul]
          ring
      _ ≤ (C * (1 + |z a i|) ^ k) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hC _) 4
      _ = C ^ 4 * (1 + ‖z a i‖) ^ (k * 4) := by rw [mul_pow, pow_mul, Real.norm_eq_abs]
  have hd (a : A) : MemLp (fun z => stochasticMetric p σ z a a) 2 ν := by
    simp only [stochasticMetric_apply]
    exact (memLp_const _).add ((memLp_finsetSum _ fun i _ => hsq a i).const_mul _)
  exact memLp_two_stochasticMetric hσ (hd a) (hd b)

omit [Fintype A] [DecidableEq A] in
/-- If two diagonal entries of the stochastic metric are square integrable, then so is the product
of their square roots. -/
theorem memLp_two_sqrt_stochasticMetric_mul {ν : Measure (A → ι → ℝ)} {p : InitHyperparams}
    {σ : ℝ → ℝ} (hσ : Measurable σ) {a b : A}
    (ha : MemLp (fun z => stochasticMetric p σ z a a) 2 ν)
    (hb : MemLp (fun z => stochasticMetric p σ z b b) 2 ν) :
    MemLp (fun z => √(stochasticMetric p σ z a a) * √(stochasticMetric p σ z b b)) 2 ν := by
  refine (ha.add hb).mono ((measurable_stochasticMetric p hσ).eval_matrix.sqrt.mul
    (measurable_stochasticMetric p hσ).eval_matrix.sqrt).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have h1 := (stochasticMetric_posSemidef p σ z).diag_nonneg (i := a)
  have h2 := (stochasticMetric_posSemidef p σ z).diag_nonneg (i := b)
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (le_abs_self _)
  simp only [Pi.add_apply]
  nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2,
    sq_nonneg (√(stochasticMetric p σ z a a) - √(stochasticMetric p σ z b b))]

omit [Fintype A] [DecidableEq A] in
/-- The preactivations of one neuron of the next layer are centered. No integrability is needed,
because the law of the neuron is symmetric. -/
theorem integral_eval_nextLayerLaw_eq_zero (ν : Measure (A → ι → ℝ)) (p : InitHyperparams)
    {σ : ℝ → ℝ} (hσ : Measurable σ) {κ : Type*} [Fintype κ] (j₀ : κ) (a : A) :
    ∫ w, w.ofLp a ∂(nextLayerLaw ν p σ κ).map (fun w => w j₀) = 0 := by
  -- it is enough to consider the batch of the sample `a` alone
  have key (ν : Measure (Unit → ι → ℝ)) :
      ∫ w, w.ofLp () ∂(nextLayerLaw ν p σ κ).map (fun w => w j₀) = 0 := by
    rw [map_eval_nextLayerLaw ν p hσ]
    have hN := measurable_multivariateGaussian_stochasticMetric (A := Unit) (ι := ι) p hσ
    have : (ν.bind fun z => multivariateGaussian 0 (stochasticMetric p σ z)).IsNegInvariant := by
      refine ⟨?_⟩
      rw [Measure.neg, Measure.map_bind hN.aemeasurable measurable_neg.aemeasurable]
      exact congrArg (Measure.bind ν) (funext fun z => Measure.map_neg_eq_self _)
    exact integral_eq_zero_of_odd (ae_of_all _ fun w => by simp)
  have h := key (ν.map fun z _ => z a)
  rw [← map_reindex_map_eval_nextLayerLaw ν p hσ j₀ fun _ : Unit => a,
    integral_map (measurable_toLp_reindex _).aemeasurable (by fun_prop)] at h
  exact h

omit [Fintype A] [DecidableEq A] in
/-- **The two-point correlator of one output neuron is the mean metric**, exactly at every width.
Source: Roberts--Yaida, arXiv 2106.10165v2, (4.73) for equal neurons. -/
theorem integral_mul_nextLayerLaw (ν : Measure (A → ι → ℝ)) (p : InitHyperparams) {σ : ℝ → ℝ}
    (hσ : Measurable σ) {κ : Type*} [Fintype κ] (j₀ : κ) (a b : A)
    (hint : Integrable
      (fun z => √(stochasticMetric p σ z a a) * √(stochasticMetric p σ z b b)) ν) :
    ∫ w, w.ofLp a * w.ofLp b ∂(nextLayerLaw ν p σ κ).map (fun w => w j₀) =
      meanMetric ν p σ a b := by
  have h := integral_coordinateMonomial_eq_wick_stochasticMetric ν p hσ j₀ ![a, b]
    (by simpa [Fin.prod_univ_two] using hint)
  have hw (z : A → ι → ℝ) := wick_pair (fun r q : Fin 2 =>
    stochasticMetric p σ z (![a, b] r) (![a, b] q))
    (fun r q => (stochasticMetric_posSemidef p σ z).isHermitian.apply _ _)
    (show (0 : Fin 2) ≠ 1 by decide)
  rw [show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide] at hw
  simp only [jointMoment_def, blockMoment_def, Fin.prod_univ_two, hw, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  exact h

omit [Fintype A] [DecidableEq A] in
/-- **The connected four-point correlator of one output neuron**, exactly at every width: it is the
sum of the vertex over the three ways to form two pairs of samples, divided by the width.

Source: Roberts--Yaida, arXiv 2106.10165v2, (4.77) for four equal neurons. -/
theorem jointCumulant_four_nextLayerLaw (ν : Measure (A → ι → ℝ)) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : n ≠ 0) (p : InitHyperparams) {σ : ℝ → ℝ} (hσ : Measurable σ) {κ : Type*}
    [Fintype κ] (j₀ : κ) (index : Fin 4 → A)
    (h2 : ∀ r, MemLp (fun z => stochasticMetric p σ z (index r) (index r)) 2 ν) :
    jointCumulant ((nextLayerLaw ν p σ κ).map fun w => w j₀) (fun r w => w.ofLp (index r)) =
      (fourPointVertex ν n p σ (index 0) (index 1) (index 2) (index 3) +
        fourPointVertex ν n p σ (index 0) (index 2) (index 1) (index 3) +
        fourPointVertex ν n p σ (index 0) (index 3) (index 1) (index 2)) / n := by
  have hs (r q : Fin 4) := memLp_two_sqrt_stochasticMetric_mul hσ (h2 r) (h2 q)
  have hG (r q : Fin 4) := memLp_two_stochasticMetric hσ (h2 r) (h2 q)
  have hi (r q s t : Fin 4) : Integrable (fun z => stochasticMetric p σ z (index r) (index q) *
      stochasticMetric p σ z (index s) (index t)) ν := (hG r q).integrable_mul (hG s t)
  have h4 := integral_coordinateMonomial_eq_wick_stochasticMetric ν p hσ j₀ index
    (((hs 0 1).integrable_mul (hs 2 3)).congr (ae_of_all _ fun z => by
      simp only [Pi.mul_apply, Fin.prod_univ_four, mul_assoc]))
  have hw (z : A → ι → ℝ) := wick_four (fun r q : Fin 4 =>
    stochasticMetric p σ z (index r) (index q))
    (fun r q => (stochasticMetric_posSemidef p σ z).isHermitian.apply _ _)
    (show (0 : Fin 4) ≠ 1 by decide) (show (0 : Fin 4) ≠ 2 by decide)
    (show (0 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 2 by decide)
    (show (1 : Fin 4) ≠ 3 by decide) (show (2 : Fin 4) ≠ 3 by decide)
  rw [show ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ by decide] at hw
  simp only [jointMoment_def, blockMoment_def, Fin.prod_univ_four, hw] at h4
  have h5 := integral_add ((hi 0 1 2 3).add (hi 0 2 1 3)) (hi 0 3 1 2)
  simp only [Pi.add_apply] at h5
  rw [integral_add (hi 0 1 2 3) (hi 0 2 1 3)] at h5
  have hm (r q : Fin 4) := integral_mul_nextLayerLaw ν p hσ j₀ (index r) (index q)
    ((hs r q).integrable one_le_two)
  rw [jointCumulant_four_of_centered _ fun r =>
    integral_eval_nextLayerLaw_eq_zero ν p hσ j₀ (index r), h4, h5]
  simp only [hm, fourPointVertex, jointCumulant_two, meanMetric, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  ring

/-- **The quartic coupling of a layer.** Its coefficient is the vertex, summed over the three ways
to form two pairs of four samples and divided by the width `n`. This is the connected four-point
correlator of one output neuron, see `coeff_quarticCouplingOfLayer_eq_jointCumulant`. The
sum over the pairings is needed: the vertex alone is not symmetric, see
`exists_fourPointVertex_perm_ne`. -/
def QuarticCouplingOfLayer (ν : Measure (A → ι → ℝ)) (n : ℕ) (p : InitHyperparams) (σ : ℝ → ℝ) :
    EvenCoupling A 2 where
  coeff q := (fourPointVertex ν n p σ (q 0) (q 1) (q 2) (q 3) +
    fourPointVertex ν n p σ (q 0) (q 2) (q 1) (q 3) +
    fourPointVertex ν n p σ (q 0) (q 3) (q 1) (q 2)) / n
  coeff_perm e q := by
    have h1 := fourPointVertex_swap_left ν n p σ
    have h2 := fourPointVertex_swap_right ν n p σ
    have h3 := fourPointVertex_swap_pairs ν n p σ
    refine congrArg (· / (n : ℝ)) ?_
    induction e using Equiv.Perm.swap_induction_on generalizing q with
    | one => rfl
    | swap_mul f x y _ ih =>
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ih]
      fin_cases x <;> fin_cases y <;> simp [Equiv.swap_apply_def] <;> grind

omit [Fintype A] [DecidableEq A] in
/-- The defining formula of the coefficients of `QuarticCouplingOfLayer`, for rewriting. -/
theorem QuarticCouplingOfLayer_coeff (ν : Measure (A → ι → ℝ)) (n : ℕ) (p : InitHyperparams)
    (σ : ℝ → ℝ) (q : Fin 4 → A) :
    (QuarticCouplingOfLayer ν n p σ).coeff q =
      (fourPointVertex ν n p σ (q 0) (q 1) (q 2) (q 3) +
        fourPointVertex ν n p σ (q 0) (q 2) (q 1) (q 3) +
        fourPointVertex ν n p σ (q 0) (q 3) (q 1) (q 2)) / n := rfl

omit [Fintype A] [DecidableEq A] in
/-- **The coupling is the connected four-point correlator of one output neuron.** -/
theorem coeff_quarticCouplingOfLayer_eq_jointCumulant (ν : Measure (A → ι → ℝ))
    [IsProbabilityMeasure ν] {n : ℕ} (hn : n ≠ 0) (p : InitHyperparams) {σ : ℝ → ℝ}
    (hσ : Measurable σ) {κ : Type*} [Fintype κ] (j₀ : κ) (index : Fin 4 → A)
    (h2 : ∀ r, MemLp (fun z => stochasticMetric p σ z (index r) (index r)) 2 ν) :
    (QuarticCouplingOfLayer ν n p σ).coeff index =
      jointCumulant ((nextLayerLaw ν p σ κ).map fun w => w j₀) (fun r w => w.ofLp (index r)) := by
  rw [jointCumulant_four_nextLayerLaw ν hn p hσ j₀ index h2, QuarticCouplingOfLayer_coeff]

omit [DecidableEq A] in
/-- **The potential of the coupling of a layer** is `1 / (8 n)` times the contraction of the vertex
itself, because the three pairings give the same sum. The factor `1 / 8` is the one of the source,
Roberts--Yaida, arXiv 2106.10165v2, (4.44). -/
theorem potential_quarticCouplingOfLayer (ν : Measure (A → ι → ℝ)) (n : ℕ) (p : InitHyperparams)
    (σ : ℝ → ℝ) (z : EuclideanSpace ℝ A) :
    (QuarticCouplingOfLayer ν n p σ).potential z =
      (∑ q : Fin 4 → A, fourPointVertex ν n p σ (q 0) (q 1) (q 2) (q 3) * ∏ r, z (q r)) /
        (8 * n) := by
  have h (e : Equiv.Perm (Fin 4)) : ∑ q : Fin 4 → A,
      fourPointVertex ν n p σ (q (e 0)) (q (e 1)) (q (e 2)) (q (e 3)) * ∏ r, z (q r) =
        ∑ q : Fin 4 → A, fourPointVertex ν n p σ (q 0) (q 1) (q 2) (q 3) * ∏ r, z (q r) :=
    Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl A)) _ _ fun q => by
      rw [← Equiv.prod_comp e fun r => z (q r)]
      rfl
  have h2 := h (Equiv.swap 1 2)
  have h3 := h (Equiv.swap 1 2 * Equiv.swap 1 3)
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, show Equiv.swap (1 : Fin 4) 2 0 = 0 by decide,
    show Equiv.swap (1 : Fin 4) 2 3 = 3 by decide, show Equiv.swap (1 : Fin 4) 3 0 = 0 by decide,
    show Equiv.swap (1 : Fin 4) 3 2 = 2 by decide] at h2 h3
  simp only [EvenCoupling.potential_two, QuarticCouplingOfLayer_coeff, div_mul_eq_mul_div, add_mul,
    ← Finset.sum_div, Finset.sum_add_distrib, h2, h3]
  norm_num [Nat.factorial]
  ring

omit [DecidableEq A] in
/-- **The potential of the coupling of a layer is a variance.** It is one eighth of the variance of
the quadratic form of the stochastic metric. The entries have to be square integrable, see
`memLp_two_stochasticMetric` and `memLp_two_stochasticMetric_of_abs_le`. -/
theorem potential_quarticCouplingOfLayer_eq_variance {ν : Measure (A → ι → ℝ)}
    [IsProbabilityMeasure ν] {n : ℕ} (hn : n ≠ 0) {p : InitHyperparams} {σ : ℝ → ℝ}
    (h2 : ∀ a b, MemLp (fun x => stochasticMetric p σ x a b) 2 ν)
    (z : EuclideanSpace ℝ A) :
    (QuarticCouplingOfLayer ν n p σ).potential z =
      Var[fun x => z.ofLp ⬝ᵥ (stochasticMetric p σ x).mulVec z.ofLp; ν] / 8 := by
  have hX (c : A × A) : MemLp (fun x => z c.1 * z c.2 * stochasticMetric p σ x c.1 c.2) 2 ν :=
    (h2 c.1 c.2).const_mul _
  have hform : (fun x : A → ι → ℝ => z.ofLp ⬝ᵥ (stochasticMetric p σ x).mulVec z.ofLp) =
      fun x => ∑ c : A × A, z c.1 * z c.2 * stochasticMetric p σ x c.1 c.2 := by
    funext x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  let e : (Fin 4 → A) ≃ (A × A) × (A × A) :=
    { toFun := fun q => ((q 0, q 1), (q 2, q 3))
      invFun := fun c => ![c.1.1, c.1.2, c.2.1, c.2.2]
      left_inv := fun q => by
        ext r
        fin_cases r <;> rfl
      right_inv := fun _ => rfl }
  have he (f : A × A → A × A → ℝ) :
      ∑ c, ∑ d, f c d = ∑ q : Fin 4 → A, f (q 0, q 1) (q 2, q 3) := by
    rw [← Fintype.sum_prod_type']
    exact (e.sum_comp fun c => f c.1 c.2).symm
  rw [potential_quarticCouplingOfLayer, hform, variance_fun_sum hX, he]
  rw [div_eq_div_iff (by positivity) (by norm_num), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, fourPointVertex,
    jointCumulant_two_eq_covariance _ (h2 _ _) (h2 _ _)]
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

omit [DecidableEq A] in
/-- The potential of the coupling of a layer is nonnegative, because it is a variance. -/
theorem potential_quarticCouplingOfLayer_nonneg {ν : Measure (A → ι → ℝ)} [IsProbabilityMeasure ν]
    (n : ℕ) {p : InitHyperparams} {σ : ℝ → ℝ}
    (h2 : ∀ a b, MemLp (fun x => stochasticMetric p σ x a b) 2 ν) (z : EuclideanSpace ℝ A) :
    0 ≤ (QuarticCouplingOfLayer ν n p σ).potential z := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [potential_quarticCouplingOfLayer]
  rw [potential_quarticCouplingOfLayer_eq_variance hn h2]
  exact div_nonneg (variance_nonneg _ _) (by norm_num)

omit [Fintype A] [DecidableEq A] in
/-- The mean metric is positive semidefinite if the entries of the stochastic metric are
integrable. -/
theorem posSemidef_meanMetric {ν : Measure (A → ι → ℝ)} {p : InitHyperparams} {σ : ℝ → ℝ}
    (hint : ∀ a b, Integrable (fun x => stochasticMetric p σ x a b) ν) :
    (meanMetric ν p σ).PosSemidef :=
  TauCeti.posSemidef_integral (ae_of_all ν (stochasticMetric_posSemidef p σ)) hint

/-- **Response formula for the two-point function under the coupling of a layer.** The centered
Gaussian law with the mean metric as covariance is deformed by the potential of
`QuarticCouplingOfLayer`, with the factor `exp (-ε V)`. This is
`Renormalization.EvenCoupling.twoPoint_isBigO` for this coupling. The potential is nonnegative
because it is a variance, see `potential_quarticCouplingOfLayer_eq_variance`.

This is not the law of the layer. The action of the source, Roberts--Yaida, arXiv 2106.10165v2,
(4.44), has the quartic term with a minus sign, and the indices of the vertex are raised by the
inverse metric. The law of the layer has exactly the two-point function `meanMetric`, see
`integral_mul_nextLayerLaw`. -/
theorem twoPoint_ofLayer_isBigO (ν : Measure (A → ι → ℝ)) [IsProbabilityMeasure ν] (n : ℕ)
    (p : InitHyperparams) {σ : ℝ → ℝ}
    (h2 : ∀ a b, MemLp (fun x => stochasticMetric p σ x a b) 2 ν) (a₁ a₂ : A) :
    (fun ε => ∫ z, z.ofLp a₁ * z.ofLp a₂
        ∂deform (multivariateGaussian 0 (meanMetric ν p σ))
          (QuarticCouplingOfLayer ν n p σ).potential ε -
      (meanMetric ν p σ a₁ a₂ -
        ε / 2 * (QuarticCouplingOfLayer ν n p σ).twoPointContraction (meanMetric ν p σ) a₁ a₂)) =O[
        nhdsWithin 0 (Set.Ici 0)] fun ε => ε ^ 2 :=
  EvenCoupling.twoPoint_isBigO (QuarticCouplingOfLayer ν n p σ) (meanMetric ν p σ)
    (posSemidef_meanMetric fun a b => (h2 a b).integrable one_le_two)
    (potential_quarticCouplingOfLayer_nonneg n h2) a₁ a₂

/-- **Response formula for the connected four-point function under the coupling of a layer.** It is
`Renormalization.EvenCoupling.fourthCumulant_isBigO` for the coupling `QuarticCouplingOfLayer`.

As in `twoPoint_ofLayer_isBigO`, the deformed Gaussian law is not the law of the layer: its
connected four-point function starts with a minus sign, whereas the one of the layer is
`+ (QuarticCouplingOfLayer ν n p σ).coeff`, see `coeff_quarticCouplingOfLayer_eq_jointCumulant`. -/
theorem fourthCumulant_ofLayer_isBigO (ν : Measure (A → ι → ℝ)) [IsProbabilityMeasure ν] (n : ℕ)
    (p : InitHyperparams) {σ : ℝ → ℝ}
    (h2 : ∀ a b, MemLp (fun x => stochasticMetric p σ x a b) 2 ν) (index : Fin 4 → A) :
    (fun ε => (jointCumulant
          (deform (multivariateGaussian 0 (meanMetric ν p σ))
            (QuarticCouplingOfLayer ν n p σ).potential ε) fun r z => z.ofLp (index r)) +
        ε * (QuarticCouplingOfLayer ν n p σ).fourPointContraction (meanMetric ν p σ) index) =O[
        nhdsWithin 0 (Set.Ici 0)] fun ε => ε ^ 2 :=
  EvenCoupling.fourthCumulant_isBigO (QuarticCouplingOfLayer ν n p σ) (meanMetric ν p σ)
    (posSemidef_meanMetric fun a b => (h2 a b).integrable one_le_two)
    (potential_quarticCouplingOfLayer_nonneg n h2) index

end RGFlow
