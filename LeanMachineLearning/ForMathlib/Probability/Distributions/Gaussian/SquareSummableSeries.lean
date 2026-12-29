/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Covariance
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OrthogonalFamilySum
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.ClosedSpan
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Gaussian series with square-summable coefficients

Let `g k` be independent standard Gaussian variables and `∑ k, a t k ^ 2 < ∞` for every `t`. The
series `X t = ∑ k, a t k * g k` need not converge absolutely, but it converges in `L²`. The limits
form a centred Gaussian process with covariance `∑ k, a s k * a t k`. The index set of the series
is arbitrary, and the convergence is along the finite subsets.

## Main results

* `ProbabilityTheory.orthonormal_toLp`: centred uncorrelated variables of variance one are
  orthonormal in `L²`.
* `ProbabilityTheory.exists_isGaussianProcess_tendsto_eLpNorm_sum`: the Gaussian series.

If the series converges almost surely, then `ProbabilityTheory.IsGaussianProcess.tsum_mul` of
Tau Ceti describes the pointwise sums.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {Ω κ T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Centred uncorrelated random variables of variance one are orthonormal in `L²`. -/
theorem orthonormal_toLp [IsProbabilityMeasure P] {g : κ → Ω → ℝ} (h2 : ∀ k, MemLp (g k) 2 P)
    (h0 : ∀ k, P[g k] = 0) (h1 : ∀ k, Var[g k; P] = 1)
    (hg : Pairwise fun j k => cov[g j, g k; P] = 0) :
    Orthonormal ℝ fun k => (h2 k).toLp (g k) := by
  classical
  refine orthonormal_iff_ite.2 fun j k => ?_
  have h : ⟪(h2 j).toLp (g j), (h2 k).toLp (g k)⟫_ℝ = cov[g j, g k; P] := by
    simp only [L2.inner_def, covariance_eq_sub (h2 j) (h2 k), h0, zero_mul, sub_zero]
    refine integral_congr_ae ?_
    filter_upwards [(h2 j).coeFn_toLp, (h2 k).coeFn_toLp] with ω h1 h2
    simp [h1, h2, mul_comm]
  rw [h]
  split_ifs with hjk
  · subst hjk
    rw [covariance_self (h2 j).aestronglyMeasurable.aemeasurable, h1]
  · exact hg hjk

/-- **Gaussian series with square-summable coefficients:** let `g k` be independent standard
Gaussian variables and `∑ k, a t k ^ 2 < ∞` for every `t`. The series `∑ k, a t k * g k` converge
in `L²` to a centred Gaussian process with covariance `∑ k, a s k * a t k`. -/
theorem exists_isGaussianProcess_tendsto_eLpNorm_sum {g : κ → Ω → ℝ} (hg : iIndepFun g P)
    (hlaw : ∀ k, HasLaw (g k) (gaussianReal 0 1) P) {a : T → κ → ℝ}
    (ha : ∀ t, Summable fun k => a t k ^ 2) :
    ∃ X : T → Ω → ℝ, IsGaussianProcess X P ∧ (∀ t, P[X t] = 0) ∧
      (∀ t, Tendsto (fun s : Finset κ => eLpNorm (fun ω => ∑ k ∈ s, a t k * g k ω - X t ω) 2 P)
        atTop (𝓝 0)) ∧
      ∀ s t, HasSum (fun k => a s k * a t k) cov[X s, X t; P] := by
  have hP : IsProbabilityMeasure P := hg.isProbabilityMeasure
  have hG (k : κ) : HasGaussianLaw (g k) P := (hlaw k).hasGaussianLaw
  have h2 (k : κ) : MemLp (g k) 2 P := (hG k).memLp_two
  have h0 (k : κ) : P[g k] = 0 := by rw [(hlaw k).integral_eq, integral_id_gaussianReal]
  have he := orthonormal_toLp h2 h0
    (fun k => by rw [(hlaw k).variance_eq, variance_id_gaussianReal, NNReal.coe_one])
    fun j k hjk => (hg.indepFun hjk).covariance_eq_zero (h2 j) (h2 k)
  set e : κ → Lp ℝ 2 P := fun k => (h2 k).toLp (g k)
  have hae (k : κ) : e k =ᵐ[P] g k := (h2 k).coeFn_toLp
  choose X hX using fun t => (he.orthogonalFamily.summable_iff_norm_sq_summable (a t)).2
    (by simpa using ha t)
  have hX' (t : T) : HasSum (fun k => a t k • e k) (X t) := hX t
  have hmem (t : T) : X t ∈ (Submodule.span ℝ (range e)).topologicalClosure :=
    mem_closure_of_tendsto (hX' t) (.of_forall fun s => Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hXG : IsGaussianProcess (fun t => ⇑(X t)) P :=
    (((iIndepFun.isGaussianProcess_of_hasGaussianLaw hG hg).congr fun k =>
      (hae k).symm).topologicalClosure_span).comp_right fun t => ⟨X t, hmem t⟩
  have hX0 (t : T) : P[X t] = 0 := by
    have hint (Y : Lp ℝ 2 P) :
        ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P _) (1 : ℝ), Y⟫_ℝ = P[Y] := by
      rw [L2.inner_indicatorConstLp_one, setIntegral_univ]
    rw [← hint]
    refine ((hX' t).mapL (innerSL ℝ _)).unique (hasSum_zero.congr_fun fun k => ?_)
    have hek : P[e k] = 0 := (integral_congr_ae (hae k)).trans (h0 k)
    rw [innerSL_apply_apply, inner_smul_right, hint, hek]
    exact mul_zero _
  refine ⟨fun t => X t, hXG, hX0, fun t => ?_, fun s t => ?_⟩
  · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hX' t)).congr fun s =>
      eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_finsetSum s fun k => a t k • e k,
      (Finset.eventually_all s).2 fun k _ => Lp.coeFn_smul (a t k) (e k),
      (Finset.eventually_all s).2 fun k _ => hae k] with ω h1 h2 h3
    rw [Pi.sub_apply, h1, Finset.sum_apply]
    refine congrArg (· - _) (Finset.sum_congr rfl fun k hk => ?_)
    rw [h2 k hk, Pi.smul_apply, h3 k hk, smul_eq_mul]
  · have h1 : cov[X s, X t; P] = ⟪X s, X t⟫_ℝ := by
      simp only [covariance_eq_sub (Lp.memLp (X s)) (Lp.memLp (X t)), hX0, zero_mul, sub_zero,
        L2.inner_def]
      exact integral_congr_ae (.of_forall fun ω => by simp [mul_comm])
    rw [h1]
    exact (he.orthogonalFamily.hasSum_inner (hX s) (hX t)).congr_fun fun k => by simp [mul_comm]

end ProbabilityTheory

end
