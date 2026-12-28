/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PartitioningScheme
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Probability.RandomField.CanonicalDist
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.WidthConvexHull
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.OrthogonalSequenceEntropy
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# A sequence with logarithmic decay: chaining works, the entropy integral does not

Let `g 0, g 1, …` be orthonormal random variables, for instance independent standard Gaussian
variables, and let `X n = g n / √(1 + log (n + 1))`. If the variables are sub-Gaussian, then the
expected supremum of `X` is finite, but the entropy integral of the canonical distance is infinite,
and the local entropy integrals are not bounded. The chaining functional of the canonical distance
is finite, and an explicit sequence of partitions shows this.

A small ball about `X m` contains no other point of the sequence, so the expected supremum over it
is zero, while the entropy integral counts all these balls.

The index space of the metric statements is any space `T` with an enumeration `z : ℕ ≃ T` for which
the distance is the canonical distance of `X`.

## Main results

* `ProbabilityTheory.expectedSup_logarithmicSequence_le`: `E sup X ≤ 4`.
* `ProbabilityTheory.lintegral_sqrt_log_externalCoveringNumber_logarithmicSequence_eq_top`: the
  entropy integral is infinite.
* `ProbabilityTheory.expectedSup_logarithmicSequence_ball_eq_zero`: the expected supremum over a
  small ball is zero.
* `ProbabilityTheory.iSup_lintegral_sqrt_log_externalCoveringNumber_logarithmicSequence_eq_top`: the
  local entropy integrals are unbounded.
* `ProbabilityTheory.chainingFunctional_logarithmicSequence_le`: the chaining functional is finite.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problems 6.6, 6.7(c) and
  6.9.
-/

open MeasureTheory Metric Set
open TauCeti (canonicalDist)
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory

/-- The square root of the logarithm of an extended nonnegative number. -/
local notation "sqrtLog(" x ")" => EReal.toENNReal (ENNReal.log x) ^ (2⁻¹ : ℝ)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The canonical distance of a weighted orthonormal sequence.** -/
theorem canonicalDist_mul_sq_of_orthonormal {ι : Type*} {g : ι → Ω → ℝ}
    (hg : ∀ i, MemLp (g i) 2 μ) (h1 : ∀ i, ∫ ω, g i ω ^ 2 ∂μ = 1)
    (h0 : Pairwise fun i j => ∫ ω, g i ω * g j ω ∂μ = 0) (a : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    canonicalDist (fun i ω => a i * g i ω) μ i j ^ 2 = a i ^ 2 + a j ^ 2 := by
  have hsq (i : ι) : Integrable (fun ω => a i ^ 2 * g i ω ^ 2) μ := (hg i).integrable_sq.const_mul _
  have hmul : Integrable (fun ω => 2 * (a i * a j) * (g i ω * g j ω)) μ :=
    ((hg i).integrable_mul (hg j)).const_mul _
  have h (ω : Ω) : (a i * g i ω - a j * g j ω) ^ 2 =
      a i ^ 2 * g i ω ^ 2 + a j ^ 2 * g j ω ^ 2 - 2 * (a i * a j) * (g i ω * g j ω) := by ring
  rw [TauCeti.canonicalDist_sq]
  simp only [h]
  refine (integral_sub ((hsq i).add (hsq j)) hmul).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hsq i) (hsq j)]
  simp only [integral_const_mul, h1, h0 hij, mul_one, mul_zero, sub_zero]

section Sequence

variable {g : ℕ → Ω → ℝ}

private lemma one_add_log_pos (n : ℕ) : 0 < 1 + Real.log (n + 1) :=
  add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by simp))

private lemma inv_sqrt_sq (n : ℕ) :
    (√(1 + Real.log (n + 1)))⁻¹ ^ 2 = (1 + Real.log (n + 1))⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (one_add_log_pos n).le]

private lemma log_add_two_le (n : ℕ) : Real.log ((n + 2 : ℕ) : ℝ) ≤ 1 + Real.log (n + 1) := by
  have h : (0 : ℝ) < n + 1 := by positivity
  have h1 : ((n + 2 : ℕ) : ℝ) ≤ Real.exp 1 * (n + 1) := by
    push_cast
    nlinarith [Real.add_one_le_exp (1 : ℝ), Nat.cast_nonneg (α := ℝ) n]
  refine (Real.log_le_log (by positivity) h1).trans_eq ?_
  rw [Real.log_mul (Real.exp_pos 1).ne' h.ne', Real.log_exp]

/-- **The expected supremum of the sequence is finite** (van Handel, Problem 6.6(a)). No
independence is needed. -/
theorem expectedSup_logarithmicSequence_le (hg : ∀ n, HasSubgaussianMGF (g n) 1 μ) :
    expectedSup (fun (n : ℕ) ω => (√(1 + Real.log (n + 1)))⁻¹ * g n ω) μ univ ≤ 4 := by
  refine (expectedSup_univ_le_of_mul_sqrt_log_le (a := 1)
    (σ := fun n : ℕ => (√(1 + Real.log (n + 1)))⁻¹.toNNReal) (fun n => ?_) fun n => ?_).trans_eq
    (by simp)
  · refine ((hg n).const_mul (√(1 + Real.log (n + 1)))⁻¹).mono (NNReal.coe_le_coe.1 (le_of_eq ?_))
    exact (mul_one _).trans (congrArg (· ^ 2) (Real.coe_toNNReal _ (by positivity)).symm)
  · rw [Real.coe_toNNReal _ (by positivity), inv_mul_le_iff₀
      (Real.sqrt_pos.2 (one_add_log_pos n)), mul_one]
    exact Real.sqrt_le_sqrt (log_add_two_le n)

variable {T : Type*} [PseudoMetricSpace T] {z : ℕ ≃ T}

private lemma dist_sq_logarithmicSequence (hg : ∀ n, MemLp (g n) 2 μ)
    (h1 : ∀ n, ∫ ω, g n ω ^ 2 ∂μ = 1) (h0 : Pairwise fun m n => ∫ ω, g m ω * g n ω ∂μ = 0)
    (hd : ∀ m n, dist (z m) (z n) =
      canonicalDist (fun (n : ℕ) ω => (√(1 + Real.log (n + 1)))⁻¹ * g n ω) μ m n) {m n : ℕ}
    (hmn : m ≠ n) :
    dist (z m) (z n) ^ 2 = (1 + Real.log (m + 1))⁻¹ + (1 + Real.log (n + 1))⁻¹ := by
  rw [hd, canonicalDist_mul_sq_of_orthonormal hg h1 h0
    (fun n : ℕ => (√(1 + Real.log (n + 1)))⁻¹) hmn, inv_sqrt_sq, inv_sqrt_sq]

/-- **The entropy integral of the sequence is infinite** (van Handel, Problem 6.6(b)). -/
theorem lintegral_sqrt_log_externalCoveringNumber_logarithmicSequence_eq_top
    (hg : ∀ n, MemLp (g n) 2 μ) (h1 : ∀ n, ∫ ω, g n ω ^ 2 ∂μ = 1)
    (h0 : Pairwise fun m n => ∫ ω, g m ω * g n ω ∂μ = 0)
    (hd : ∀ m n, dist (z m) (z n) =
      canonicalDist (fun (n : ℕ) ω => (√(1 + Real.log (n + 1)))⁻¹ * g n ω) μ m n) :
    ∫⁻ ε in Ioi (0 : ℝ),
      sqrtLog((externalCoveringNumber ε.toNNReal (univ : Set T) : ℕ∞)) = ∞ := by
  have h := setLIntegral_sqrt_log_externalCoveringNumber_range_eq_top_of_dist_sq_eq
    (fun m n => dist_sq_logarithmicSequence hg h1 h0 hd) one_pos
  rw [z.surjective.range_eq] at h
  exact top_le_iff.1 (h.symm.trans_le (lintegral_mono_set Ioo_subset_Ioi_self))

/-- **The expected supremum over a small ball is zero** (van Handel, Problem 6.6(c)): the ball about
`X m` of a radius `ε < 1 / √(1 + log (m + 1))` contains no other variable of the sequence. -/
theorem expectedSup_logarithmicSequence_ball_eq_zero (hg : ∀ n, MemLp (g n) 2 μ)
    (h1 : ∀ n, ∫ ω, g n ω ^ 2 ∂μ = 1) (h0 : Pairwise fun m n => ∫ ω, g m ω * g n ω ∂μ = 0)
    (hmean : ∀ n, ∫ ω, g n ω ∂μ = 0) {m : ℕ} {ε : ℝ} (hε : ε < (√(1 + Real.log (m + 1)))⁻¹) :
    expectedSup (fun (n : ℕ) ω => (√(1 + Real.log (n + 1)))⁻¹ * g n ω) μ
      {n | canonicalDist (fun (n : ℕ) ω => (√(1 + Real.log (n + 1)))⁻¹ * g n ω) μ m n ≤ ε} = 0 := by
  have hsub : {n | canonicalDist (fun (n : ℕ) ω => (√(1 + Real.log (n + 1)))⁻¹ * g n ω) μ m n
      ≤ ε} ⊆ {m} := fun n hn => by
    by_contra hne
    have h2 := canonicalDist_mul_sq_of_orthonormal hg h1 h0
      (fun n : ℕ => (√(1 + Real.log (n + 1)))⁻¹) (Ne.symm hne)
    have h3 := pow_lt_pow_left₀ ((mem_ofPred.1 hn).trans_lt hε)
      (TauCeti.canonicalDist_nonneg _ _ _ _) two_ne_zero
    rw [h2] at h3
    linarith [sq_nonneg (√(1 + Real.log (n + 1)))⁻¹]
  refine nonpos_iff_eq_zero.1 (iSup₂_le fun F hF => iSup_le fun hFs => ?_)
  obtain rfl : F = {m} := (Finset.subset_singleton_iff'.2 fun n hn => hsub (hFs hn)).antisymm
    (by
      obtain ⟨n, hn⟩ := hF
      rw [Finset.singleton_subset_iff, ← (hsub (hFs hn) : n = m)]
      exact hn)
  simp [integral_const_mul, hmean]

/-- **The local entropy integrals of the sequence are unbounded** (van Handel, Problem 6.7(c)), so
the chaining bound with local covering numbers is not sharp either. -/
theorem iSup_lintegral_sqrt_log_externalCoveringNumber_logarithmicSequence_eq_top
    (hg : ∀ n, MemLp (g n) 2 μ) (h1 : ∀ n, ∫ ω, g n ω ^ 2 ∂μ = 1)
    (h0 : Pairwise fun m n => ∫ ω, g m ω * g n ω ∂μ = 0)
    (hd : ∀ m n, dist (z m) (z n) =
      canonicalDist (fun (n : ℕ) ω => (√(1 + Real.log (n + 1)))⁻¹ * g n ω) μ m n)
    {c : ℝ} (hc : 2 ≤ c) :
    ⨆ t : T, ∫⁻ ε in Ioi (0 : ℝ),
      sqrtLog((externalCoveringNumber ε.toNNReal (closedBall t (c * ε)) : ℕ∞)) = ∞ := by
  have h := iSup_lintegral_sqrt_log_externalCoveringNumber_closedBall_eq_top_of_dist_sq_eq
    (fun m n => dist_sq_logarithmicSequence hg h1 h0 hd) hc
  simp only [z.surjective.range_eq, univ_inter] at h
  rwa [← z.surjective.iSup_comp]

/-- **The chaining functional of the sequence is finite** (van Handel, Problem 6.9). -/
theorem chainingFunctional_logarithmicSequence_le (hg : ∀ n, MemLp (g n) 2 μ)
    (h1 : ∀ n, ∫ ω, g n ω ^ 2 ∂μ = 1) (h0 : Pairwise fun m n => ∫ ω, g m ω * g n ω ∂μ = 0)
    (hd : ∀ m n, dist (z m) (z n) =
      canonicalDist (fun (n : ℕ) ω => (√(1 + Real.log (n + 1)))⁻¹ * g n ω) μ m n)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    chainingFunctional α T ≤ ENNReal.ofReal (4 / (α * (1 - α))) := by
  refine (chainingFunctional_le_of_dist_le_div_sqrt_log (K := 2) z.symm.injective
    (fun s t hst hle => ?_) hα hα1).trans_eq (by norm_num)
  obtain ⟨m, rfl⟩ := z.surjective s
  obtain ⟨n, rfl⟩ := z.surjective t
  rw [z.symm_apply_apply] at hle ⊢
  rw [z.symm_apply_apply] at hle
  have hlog : 0 < Real.log ((m + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega))
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [dist_sq_logarithmicSequence hg h1 h0 hd fun h => hst (congrArg z h), div_pow,
    Real.sq_sqrt hlog.le]
  have h2 : (1 + Real.log (m + 1))⁻¹ ≤ (Real.log ((m + 2 : ℕ) : ℝ))⁻¹ :=
    inv_anti₀ hlog (log_add_two_le m)
  have h3 : (1 + Real.log (n + 1))⁻¹ ≤ (1 + Real.log (m + 1))⁻¹ :=
    inv_anti₀ (one_add_log_pos m) (by gcongr)
  have h4 : 0 < (Real.log ((m + 2 : ℕ) : ℝ))⁻¹ := inv_pos.2 hlog
  refine (add_le_add h2 (h3.trans h2)).trans ?_
  rw [div_eq_mul_inv, NNReal.coe_ofNat]
  linarith

end Sequence

end ProbabilityTheory

end
