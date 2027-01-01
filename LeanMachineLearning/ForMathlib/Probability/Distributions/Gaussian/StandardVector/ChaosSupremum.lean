/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.QuadraticFormSubgamma
import LeanMachineLearning.ForMathlib.Probability.Moments.MixedTailEntropy
import TauCeti.Topology.Instances.Matrix

/-!
# The supremum of a Gaussian chaos of order two

A quadratic form `xᵀ A x` in independent standard normal variables is a process indexed by the
matrix `A`. Its increments have a Gaussian part, of the size of the Hilbert–Schmidt norm, and an
exponential part, of the size of the operator norm. Chaining with both norms bounds the supremum
over a set of matrices by two entropy integrals.

## Main results

* `TauCeti.Probability.measure_exists_lt_dotProduct_mulVec_sub_trace_le`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.10, for symmetric matrices with zero diagonal.
-/

public section

open MeasureTheory Metric ProbabilityTheory Real Set Matrix
open scoped ENNReal NNReal Matrix

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The Hilbert–Schmidt norm is the Euclidean norm of the vector of entries. -/
private lemma nnnorm_sq_toLp_entries (A : Matrix ι ι ℝ) :
    ‖WithLp.toLp 2 (fun p : ι × ι ↦ A p.1 p.2)‖₊ ^ 2 = ∑ i, ∑ j, ‖A i j‖₊ ^ 2 := by
  rw [← NNReal.coe_inj]
  push_cast
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

/-- The bound for countably many matrices. -/
private lemma measure_exists_lt_le_of_countable {T : Type*} [Countable T] (A : T → Matrix ι ι ℝ)
    (t₀ : T) {u : ℝ≥0}
    (hu : 1 ≤ u) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1) {x | ∃ t, u * (255 * (∫⁻ ε in Ioi (0 : ℝ),
        (ENNReal.log (externalCoveringNumber ε.toNNReal (range fun t ↦
          WithLp.toLp 2 (fun p : ι × ι ↦ A t p.1 p.2)) : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)) +
      336 * ∫⁻ ε in Ioi (0 : ℝ), (ENNReal.log (externalCoveringNumber ε.toNNReal (range fun t ↦
          toEuclideanCLM (𝕜 := ℝ) (A t)) : ℝ≥0∞)).toENNReal) <
        ENNReal.ofReal (x ⬝ᵥ ((A t - A t₀) *ᵥ x) - (A t - A t₀).trace)} ≤
      ENNReal.ofReal (exp (-u)) := by
  have h (s t : T) : TauCeti.HasSubgammaMGF (fun x : ι → ℝ ↦ (x ⬝ᵥ (A s *ᵥ x) - (A s).trace) -
      (x ⬝ᵥ (A t *ᵥ x) - (A t).trace) - ((0 : ℝ≥0) : ℝ) * dist
        (WithLp.toLp 2 (fun p : ι × ι ↦ A s p.1 p.2)) (WithLp.toLp 2 (fun p : ι × ι ↦ A t p.1 p.2)))
      ((3 / 2 * nnDist (WithLp.toLp 2 (fun p : ι × ι ↦ A s p.1 p.2))
        (WithLp.toLp 2 (fun p : ι × ι ↦ A t p.1 p.2))) ^ 2)
      (2 * nnDist (toEuclideanCLM (𝕜 := ℝ) (A s)) (toEuclideanCLM (𝕜 := ℝ) (A t)))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    have h1 := hasSubgammaMGF_dotProduct_mulVec_sub_trace_pi_gaussianReal (A s - A t)
    have h2 : WithLp.toLp 2 (fun p : ι × ι ↦ A s p.1 p.2) - WithLp.toLp 2
        (fun p : ι × ι ↦ A t p.1 p.2) = WithLp.toLp 2 (fun p : ι × ι ↦ (A s - A t) p.1 p.2) := rfl
    rw [← nnnorm_sq_toLp_entries] at h1
    rw [nnDist_eq_nnNorm, nnDist_eq_nnNorm, h2, ← map_sub, mul_pow]
    refine (h1.congr (.of_forall fun x ↦ ?_)).mono ?_ le_rfl
    · simp only [sub_mulVec, dotProduct_sub, trace_sub]
      push_cast
      ring
    · gcongr
      rw [← NNReal.coe_le_coe]
      norm_num
  refine le_trans (measure_mono fun x hx ↦ hx.imp fun t ht ↦ ?_)
    (measure_exists_lt_sub_le_of_lintegral_log h t₀ hu)
  refine (lt_of_eq_of_lt ?_ ht).trans_eq ?_
  · have e1 : (170 : ℝ≥0∞) * ((0 : ℝ≥0) + (3 / 2 : ℝ≥0)) = 255 := by
      have : (170 : ℝ≥0) * (0 + 3 / 2) = 255 := by rw [← NNReal.coe_inj]; push_cast; norm_num
      exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ≥0∞) this
    have e2 : (168 : ℝ≥0∞) * (2 : ℝ≥0) = 336 := by norm_num
    rw [e1, e2]
  · simp only [sub_mulVec, dotProduct_sub, trace_sub]
    ring_nf

/-- **The supremum of a Gaussian chaos of order two** (Boucheron, Lugosi and Massart,
Exercise 13.10). Let `x` have independent standard normal coordinates, and let `𝒯` be any set of
real matrices with `A₀ ∈ 𝒯`. Let `E` be `255` times the integral of the square root of the entropy
of `𝒯` in the Hilbert–Schmidt norm, plus `336` times the integral of its entropy in the operator
norm. Then
`sup_{A ∈ 𝒯} (xᵀ (A - A₀) x - tr (A - A₀))` exceeds `u E` with probability at most `exp (-u)`, for
all `u ≥ 1`. The entropies are logarithms of covering numbers by balls with any centres. -/
theorem measure_exists_lt_dotProduct_mulVec_sub_trace_le (𝒯 : Set (Matrix ι ι ℝ))
    {A₀ : Matrix ι ι ℝ} (hA₀ : A₀ ∈ 𝒯) {u : ℝ≥0} (hu : 1 ≤ u) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1) {x | ∃ A ∈ 𝒯, u * (255 * (∫⁻ ε in Ioi (0 : ℝ),
        (ENNReal.log (externalCoveringNumber ε.toNNReal ((fun A : Matrix ι ι ℝ ↦
          WithLp.toLp 2 (fun p : ι × ι ↦ A p.1 p.2)) '' 𝒯) : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)) +
      336 * ∫⁻ ε in Ioi (0 : ℝ), (ENNReal.log (externalCoveringNumber ε.toNNReal
          (toEuclideanCLM (𝕜 := ℝ) '' 𝒯) : ℝ≥0∞)).toENNReal) <
        ENNReal.ofReal (x ⬝ᵥ ((A - A₀) *ᵥ x) - (A - A₀).trace)} ≤
      ENNReal.ofReal (exp (-u)) := by
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense 𝒯
  have hc : (insert ⟨A₀, hA₀⟩ s).Countable := hs.insert _
  have := hc.to_subtype
  let t₀ : ↥(insert (⟨A₀, hA₀⟩ : 𝒯) s) := ⟨_, mem_insert _ _⟩
  have hmono {E : Type _} [PseudoMetricSpace E] (φ : Matrix ι ι ℝ → E) (ε : ℝ) :
      (ENNReal.log (externalCoveringNumber ε.toNNReal
        (range fun t : ↥(insert (⟨A₀, hA₀⟩ : 𝒯) s) ↦ φ t) : ℝ≥0∞)).toENNReal ≤
        (ENNReal.log (externalCoveringNumber ε.toNNReal (φ '' 𝒯) : ℝ≥0∞)).toENNReal :=
    EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (ENat.toENNReal_mono
      (externalCoveringNumber_mono_set (range_subset_iff.2 fun t ↦
        mem_image_of_mem φ t.val.property))))
  refine le_trans (measure_mono fun x hx ↦ ?_)
    (measure_exists_lt_le_of_countable (fun t : ↥(insert (⟨A₀, hA₀⟩ : 𝒯) s) ↦ t.val.val) t₀ hu)
  obtain ⟨A, hA, hlt⟩ := hx
  have hcont : Continuous fun A : 𝒯 ↦
      ENNReal.ofReal (x ⬝ᵥ ((A.val - A₀) *ᵥ x) - (A.val - A₀).trace) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  obtain ⟨B, hB, hBs⟩ := hsd.inter_open_nonempty _ (isOpen_lt continuous_const hcont) ⟨⟨A, hA⟩, hlt⟩
  refine ⟨⟨B, mem_insert_of_mem _ hBs⟩, lt_of_le_of_lt ?_ hB⟩
  gcongr
  · exact hmono (fun A ↦ WithLp.toLp 2 (fun p : ι × ι ↦ A p.1 p.2)) _
  · exact hmono (toEuclideanCLM (𝕜 := ℝ)) _

end TauCeti.Probability
