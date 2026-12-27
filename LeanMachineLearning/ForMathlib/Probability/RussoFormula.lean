/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.MultilinearExtension
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSum
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Russo's formula for product measures

Let each factor of a finite product be the convex combination
`(1 - pᵢ) • ν₀ i + pᵢ • ν₁ i` of two measures. The integral of `f` against the product is then the
multilinear extension, at `p`, of the integrals of `f` against the `2 ^ |ι|` products of `ν₀`'s and
`ν₁`'s. Hence its partial derivative in `pᵢ` is obtained by replacing the `i`-th factor by `ν₁ i`,
respectively `ν₀ i`, and subtracting.

For two-point factors this is the Margulis–Russo formula; see
`LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso`.

## Main results

* `MeasureTheory.integral_pi_eq_multilinearExtension`
* `MeasureTheory.hasDerivWithinAt_integral_pi_convexCombination`
* `MeasureTheory.integral_pi_bernoulliMeasure_eq_multilinearExtension`

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 8.5.
-/

public section

open Finset Function Set Filter ProbabilityTheory
open scoped NNReal Topology

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν₀ ν₁ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (ν₀ i)] [∀ i, SigmaFinite (ν₁ i)]
  {f : (∀ i, α i) → E}

/-- **Integrals against a product of convex combinations** are the multilinear extension of the
integrals against the products of the extreme factors. -/
theorem integral_pi_eq_multilinearExtension {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hf : ∀ q : ι → Bool, Integrable f (Measure.pi fun i => if q i then ν₁ i else ν₀ i)) :
    ∫ x, f x ∂Measure.pi (fun i => (p i).toNNReal • ν₁ i + (1 - p i).toNNReal • ν₀ i) =
      multilinearExtension
        (fun q => ∫ x, f x ∂Measure.pi fun i => if q i then ν₁ i else ν₀ i) p := by
  have (i : ι) (b : Bool) : SigmaFinite (if b then ν₁ i else ν₀ i) := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  have hmix : (fun i => (p i).toNNReal • ν₁ i + (1 - p i).toNNReal • ν₀ i) = fun i =>
      ∑ b : Bool, (if b then p i else 1 - p i).toNNReal • (if b then ν₁ i else ν₀ i) := by
    simp
  rw [hmix, Measure.pi_fintypeSum_smul, integral_finsetSum_measure
    fun q _ => (hf q).smul_measure_nnreal, multilinearExtension_def]
  refine sum_congr rfl fun q _ => ?_
  have h01 (i : ι) : 0 ≤ if q i then p i else 1 - p i := by
    cases q i <;> simp [(hp i).1, (hp i).2]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_prod]
  exact congrArg (· • _) (prod_congr rfl fun i _ => Real.coe_toNNReal _ (h01 i))

omit [Fintype ι] [∀ i, SigmaFinite (ν₀ i)] [∀ i, SigmaFinite (ν₁ i)] in
/-- Choosing the extreme value `b` of the `i`-th parameter replaces the `i`-th factor. -/
private theorem pi_convexCombination_update (p : ι → ℝ) (i : ι) (b : Bool) :
    (fun j => (update p i (if b then 1 else 0) j).toNNReal • ν₁ j +
        (1 - update p i (if b then 1 else 0) j).toNNReal • ν₀ j) =
      update (fun j => (p j).toNNReal • ν₁ j + (1 - p j).toNNReal • ν₀ j) i
        (if b then ν₁ i else ν₀ i) := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · cases b <;> simp
  · simp [update_of_ne hj]

/-- **Russo's formula** for a product of convex combinations: along a curve of parameters in the
cube, the derivative of `∫ f` in the `i`-th parameter is the difference of the integrals with the
`i`-th factor replaced by `ν₁ i` and by `ν₀ i`. -/
theorem hasDerivWithinAt_integral_pi_convexCombination {p : ℝ → ι → ℝ} {p' : ι → ℝ}
    {s : Set ℝ} {x : ℝ} (hp01 : ∀ t ∈ s, ∀ i, p t i ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i, HasDerivWithinAt (fun t => p t i) (p' i) s x)
    (hf : ∀ q : ι → Bool, Integrable f (Measure.pi fun i => if q i then ν₁ i else ν₀ i)) :
    HasDerivWithinAt
      (fun t => ∫ y, f y ∂Measure.pi fun i =>
        (p t i).toNNReal • ν₁ i + (1 - p t i).toNNReal • ν₀ i)
      (∑ i, p' i •
        ((∫ y, f y ∂Measure.pi (update
            (fun j => (p x j).toNNReal • ν₁ j + (1 - p x j).toNNReal • ν₀ j) i (ν₁ i))) -
          ∫ y, f y ∂Measure.pi (update
            (fun j => (p x j).toNNReal • ν₁ j + (1 - p x j).toNNReal • ν₀ j) i (ν₀ i)))) s x := by
  by_cases hacc : AccPt x (𝓟 s)
  swap
  · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_not_accPt hacc)
  -- at an accumulation point of `s` the parameters lie in the cube by continuity
  have hpx (i : ι) : p x i ∈ Icc (0 : ℝ) 1 := isClosed_Icc.closure_subset <|
    (hp i).continuousWithinAt.mem_closure hacc.clusterPt.mem_closure fun t ht => hp01 t ht i
  have h := HasDerivWithinAt.multilinearExtension hp
    fun q => ∫ y, f y ∂Measure.pi fun i => if q i then ν₁ i else ν₀ i
  refine (h.congr (fun t ht => integral_pi_eq_multilinearExtension (hp01 t ht) hf)
    (integral_pi_eq_multilinearExtension hpx hf)).congr_deriv
    (sum_congr rfl fun i _ => ?_)
  have hface (b : Bool) : ∫ y, f y ∂Measure.pi (update
        (fun j => (p x j).toNNReal • ν₁ j + (1 - p x j).toNNReal • ν₀ j) i
        (if b then ν₁ i else ν₀ i)) =
      multilinearExtension (fun q => ∫ y, f y ∂Measure.pi fun j => if q j then ν₁ j else ν₀ j)
        (update (p x) i (if b then 1 else 0)) := by
    rw [← pi_convexCombination_update]
    refine integral_pi_eq_multilinearExtension (fun j => ?_) hf
    rcases eq_or_ne j i with rfl | hj
    · cases b <;> simp
    · simpa [update_of_ne hj] using hpx j
  have h1 := hface true
  have h0 := hface false
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
  rw [h1, h0]

/-- **The Bernoulli cube.** The integral against independent Bernoulli coordinates with parameters
`p i` is the multilinear extension at `p`. -/
theorem integral_pi_bernoulliMeasure_eq_multilinearExtension [CompleteSpace E]
    (p : ι → unitInterval)
    (c : (ι → Bool) → E) :
    ∫ q, c q ∂Measure.pi (fun i => Ber(true, false, p i)) =
      multilinearExtension c (fun i => (p i : ℝ)) := by
  have hmix : (fun i => Ber(true, false, p i)) = fun i =>
      (p i : ℝ).toNNReal • Measure.dirac true + (1 - (p i : ℝ)).toNNReal • Measure.dirac false := by
    funext i
    rw [bernoulliMeasure_def]
    congr 2
    · exact NNReal.eq (Real.coe_toNNReal _ (p i).property.1).symm
    · exact NNReal.eq (Real.coe_toNNReal _ (sub_nonneg.2 (p i).property.2)).symm
  have hv (q : ι → Bool) : (Measure.pi fun i => if q i then Measure.dirac true else
      Measure.dirac false) = Measure.dirac q := by
    refine (congrArg Measure.pi (funext fun i => ?_)).trans (Measure.pi_dirac q)
    cases q i <;> simp
  rw [hmix, integral_pi_eq_multilinearExtension (fun i => (p i).property) fun q => ?_]
  · simp only [hv, integral_dirac]
  · rw [hv]
    exact integrable_dirac (by simp)

end MeasureTheory
