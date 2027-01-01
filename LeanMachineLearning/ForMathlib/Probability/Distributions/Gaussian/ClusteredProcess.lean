/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Probability.RandomField.CanonicalDist
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MajorizingMeasure
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SharpExpectedMaximum
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.WidthConvexHull
import LeanMachineLearning.ForMathlib.Probability.Moments.LabelledChaining
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.ClusterEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Real.Sqrt

/-!
# A Gaussian process for which local covering numbers improve the entropy integral

The chaining bound `E sup X ≤ 80 sup_t ∫ √(log N(B(t, 8 ε), ε)) dε` counts only the points near `t`
at every scale. This file has finite Gaussian processes for which it is sharp, up to a constant,
while the entropy integral `∫ √(log N(T, ε)) dε` is larger by an arbitrary factor.

The process has `n` clusters: `X (k, j) = g k + 2 ^ (-k) h (k, j)` with independent standard
Gaussian variables and `⌈exp (4 ^ k)⌉` points in the cluster `k`. This is the process on the leaves
of a tree of depth two whose vertices at the first level have different numbers of children. The
entropy integral of every cluster is of order one, but it comes from a scale of its own. The
expected supremum and the local entropy integrals are of order `√(log n)`, and the entropy integral
is at least `n / 4`.

## Main results

* `ProbabilityTheory.exists_isGaussianProcess_local_entropy_sharp`: the example.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 6.7(b).
-/

open MeasureTheory Metric Set
open TauCeti (canonicalDist)
open scoped ENNReal NNReal RealInnerProductSpace

public section

namespace ProbabilityTheory

/-- The square root of the logarithm of an extended nonnegative number. -/
local notation "sqrtLog(" x ")" => EReal.toENNReal (ENNReal.log x) ^ (2⁻¹ : ℝ)

/-- The mutual distances of the vectors `e k + a t • e t`, where `k` is the cluster of `t`. -/
private lemma dist_sq_of_orthonormal {E κ T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq κ] {e : κ ⊕ T → E} (he : Orthonormal ℝ e) (cl : T → κ) (a : T → ℝ) {s t : T}
    (hst : s ≠ t) :
    dist (e (.inl (cl s)) + a s • e (.inr s)) (e (.inl (cl t)) + a t • e (.inr t)) ^ 2 =
      (if cl s = cl t then 0 else 2) + (a s ^ 2 + a t ^ 2) := by
  classical
  rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.1 he, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, ite_true, hst,
    conj_trivial]
  split_ifs <;> ring

/-- The bound of the local entropy integrals is of order `√(log n)`. -/
private lemma three_add_sqrt_log_le {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    3 + 2 * √(Real.log (n + K)) ≤ (8 + 4 * √(Real.log (1 + K))) * √(Real.log n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / 2 ≤ √(Real.log n) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (Real.log_le_log two_pos hn'))
    linarith [Real.log_two_gt_d9]
  have h2 : √(Real.log (n + K)) ≤ √(Real.log n) + √(Real.log (1 + K)) := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_add_le_add_sqrt _ _)
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  nlinarith [Real.sqrt_nonneg (Real.log (1 + K))]

section Cluster

variable {Ω T : Type*} [PseudoMetricSpace T] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : T → Ω → ℝ} {cl : T → ℕ} {n : ℕ}

/-- The mutual distances of the points in the example. -/
private lemma dist_bounds (hsq : ∀ s t, s ≠ t → dist s t ^ 2 = (if cl s = cl t then 0 else 2) +
      (((2⁻¹ : ℝ) ^ cl s) ^ 2 + ((2⁻¹ : ℝ) ^ cl t) ^ 2)) :
    (∀ s t, s ≠ t → cl s = cl t → (2⁻¹ : ℝ) ^ cl s ≤ dist s t) ∧
      (∀ s t, cl s ≠ cl t → 1 ≤ dist s t) ∧ (∀ s t : T, dist s t ≤ 2) ∧
      ∀ s t, cl s = cl t → dist s t ≤ 2 * 2⁻¹ ^ cl s := by
  have ha (k : ℕ) : 0 < (2⁻¹ : ℝ) ^ k ∧ (2⁻¹ : ℝ) ^ k ≤ 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  refine ⟨fun s t hst h => ?_, fun s t h => ?_, fun s t => ?_, fun s t h => ?_⟩
  · refine (sq_le_sq₀ (by positivity) dist_nonneg).1 ?_
    rw [hsq s t hst, ite_eq_left h, zero_add]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine (sq_le_sq₀ (by positivity) dist_nonneg).1 ?_
    rw [hsq s t fun e => h (congrArg cl e), ite_eq_right h]
    linarith [sq_nonneg ((2⁻¹ : ℝ) ^ cl s), sq_nonneg ((2⁻¹ : ℝ) ^ cl t)]
  · rcases eq_or_ne s t with rfl | hst
    · simp
    refine (sq_le_sq₀ dist_nonneg zero_le_two).1 ?_
    rw [hsq s t hst]
    have h1 := pow_le_one₀ (n := 2) (ha (cl s)).1.le (ha (cl s)).2
    have h2 := pow_le_one₀ (n := 2) (ha (cl t)).1.le (ha (cl t)).2
    split_ifs <;> linarith
  · rcases eq_or_ne s t with rfl | hst
    · simp
    refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
    rw [hsq s t hst, ite_eq_left h, ← h, mul_pow]
    linarith [sq_nonneg ((2⁻¹ : ℝ) ^ cl s)]

/-- Sudakov's inequality for one point from every cluster. -/
private lemma sqrt_log_le_expectedSup (hX : IsGaussianProcess X P) (h0 : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hd : ∀ s t, dist s t = canonicalDist X P s t) (hfar : ∀ s t, cl s ≠ cl t → 1 ≤ dist s t)
    (hn : 0 < n) (hcl : ∀ k < n, ∃ t, cl t = k) :
    ENNReal.ofReal √(Real.log n) ≤ 8 * expectedSup X P univ := by
  classical
  have : Nonempty T := ⟨(hcl 0 hn).choose⟩
  choose! p hp using hcl
  have hF : ((Finset.range n).image p).Nonempty := (Finset.nonempty_range_iff.2 hn.ne').image p
  have h := hX.mul_sqrt_log_card_div_le_integral_sup' h0 hF (ε := 1) (by
    simp only [Finset.mem_image, Finset.mem_range]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
    rw [← hd]
    refine hfar _ _ fun h => hij ?_
    rw [hp i hi, hp j hj] at h
    rw [h])
  rw [Finset.card_image_of_injOn (fun i hi j hj hij => by
    rw [← hp i (Finset.mem_range.1 hi), hij, hp j (Finset.mem_range.1 hj)]), Finset.card_range,
    one_mul] at h
  have hlog : √(Real.log n) ≤ 8 * √(Real.log n / (2 * Real.pi * Real.log 2)) := by
    have h2 := Real.log_pos one_lt_two
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hc : 2 * Real.pi * Real.log 2 ≤ 8 ^ 2 := by
      nlinarith [Real.log_two_lt_d9, Real.pi_lt_d2]
    linarith [mul_le_mul_of_nonneg_left hc (Real.log_natCast_nonneg n)]
  refine (ENNReal.ofReal_le_ofReal (hlog.trans
    (mul_le_mul_of_nonneg_left h (by norm_num)))).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (ofReal_integral_sup'_le_expectedSup hF (subset_univ _)) _

/-- The chaining bound with local covering numbers of balls of radius `c ε`, `c ≥ 8`. -/
private lemma expectedSup_le_iSup_lintegral (hX : IsGaussianProcess X P)
    (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) (hd : ∀ s t, dist s t = canonicalDist X P s t) {c : ℝ}
    (hc : 8 ≤ c) : expectedSup X P univ ≤ 80 * ⨆ t : T, ∫⁻ ε in Ioi (0 : ℝ),
      sqrtLog((externalCoveringNumber ε.toNNReal (closedBall t (c * ε)) : ℕ∞)) := by
  refine (expectedSup_le_iSup_lintegral_sqrt_log_externalCoveringNumber_closedBall
    (hX.hasSubgaussianMGF_fun_sub_nnDist h0 hd) h0 univ).trans (mul_le_mul_right (iSup_mono fun t =>
      setLIntegral_mono' measurableSet_Ioi fun ε hε => ENNReal.monotone_sqrt_log
        (ENat.toENNReal_mono (externalCoveringNumber_mono_set (closedBall_subset_closedBall
          (mul_le_mul_of_nonneg_right hc (le_of_lt hε)))))) _)

/-- The three bounds for a Gaussian process whose index space has the distances of the example. -/
private lemma cluster_bounds [Fintype T] (hX : IsGaussianProcess X P)
    (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) (hd : ∀ s t, dist s t = canonicalDist X P s t)
    (hsq : ∀ s t, s ≠ t → dist s t ^ 2 = (if cl s = cl t then 0 else 2) +
      (((2⁻¹ : ℝ) ^ cl s) ^ 2 + ((2⁻¹ : ℝ) ^ cl t) ^ 2)) (hn : 2 ≤ n) (hcl : ∀ t, cl t < n)
    (hcard : ∀ k, (Finset.card {t | cl t = k} : ℝ) ≤ 2 * Real.exp (4 ^ k))
    (hcard' : ∀ k < n, Real.exp (4 ^ k) ≤ Finset.card {t | cl t = k}) {c C : ℝ} (hc : 8 ≤ c)
    (hC : C = 8 + 4 * √(Real.log (1 + ∑ k ∈ Finset.range ⌈2 * c⌉₊, 2 * Real.exp (4 ^ k)))) :
    ⨆ t : T, ∫⁻ ε in Ioi (0 : ℝ),
        sqrtLog((externalCoveringNumber ε.toNNReal (closedBall t (c * ε)) : ℕ∞)) ≤
      ENNReal.ofReal (80 * C) * expectedSup X P univ ∧
    expectedSup X P univ ≤ ENNReal.ofReal (80 * C * √(Real.log n)) ∧
    ENNReal.ofReal (n / 4) ≤ ∫⁻ ε in Ioi (0 : ℝ),
      sqrtLog((externalCoveringNumber ε.toNNReal (univ : Set T) : ℕ∞)) := by
  obtain ⟨h1, h2, h3, h4⟩ := dist_bounds hsq
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hloc : ⨆ t : T, ∫⁻ ε in Ioi (0 : ℝ),
      sqrtLog((externalCoveringNumber ε.toNNReal (closedBall t (c * ε)) : ℕ∞)) ≤
        ENNReal.ofReal (C * √(Real.log n)) := iSup_le fun t => by
    refine (lintegral_sqrt_log_externalCoveringNumber_closedBall_le_of_cluster h2 h3 h4 hcl hcard
      t c).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hC]
    exact three_add_sqrt_log_le (Finset.sum_nonneg fun k _ => by positivity) hn
  refine ⟨hloc.trans ?_, ?_,
    ofReal_div_four_le_lintegral_sqrt_log_externalCoveringNumber_of_cluster h1 hcard'⟩
  · have h5 := sqrt_log_le_expectedSup (n := n) hX h0 hd h2 (by omega) fun k hk => by
      have h6 := (Real.exp_pos _).trans_le (hcard' k hk)
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (Nat.cast_pos.1 h6)
      exact ⟨t, (Finset.mem_filter.1 ht).2⟩
    rw [ENNReal.ofReal_mul hC0]
    refine (mul_le_mul_right h5 _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul hC0]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  · refine (expectedSup_le_iSup_lintegral hX h0 hd hc).trans
      ((mul_le_mul_right hloc _).trans_eq ?_)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]

end Cluster

/-- **The chaining bound with local covering numbers can be sharp when the entropy integral is not**
(van Handel, Problem 6.7(b)): for every `c ≥ 8` there is a constant `C`, and for every `n ≥ 2` there
is a centred Gaussian process on a finite set `T` with its canonical distance, such that the local
entropy integrals are at most `C E sup X`, while `E sup X ≤ C √(log n)` and the entropy integral of
`T` is at least `n / 4`. -/
theorem exists_isGaussianProcess_local_entropy_sharp {c : ℝ} (hc : 8 ≤ c) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∃ (T Ω : Type) (_ : Finite T) (_ : PseudoMetricSpace T)
      (_ : MeasurableSpace Ω) (P : Measure Ω) (X : T → Ω → ℝ), IsGaussianProcess X P ∧
      (∀ t, ∫ ω, X t ω ∂P = 0) ∧ (∀ s t, dist s t = canonicalDist X P s t) ∧
      ⨆ t : T, ∫⁻ ε in Ioi (0 : ℝ),
          sqrtLog((externalCoveringNumber ε.toNNReal (closedBall t (c * ε)) : ℕ∞)) ≤
        ENNReal.ofReal C * expectedSup X P univ ∧
      expectedSup X P univ ≤ ENNReal.ofReal (C * √(Real.log n)) ∧
      ENNReal.ofReal (n / 4) ≤ ∫⁻ ε in Ioi (0 : ℝ),
        sqrtLog((externalCoveringNumber ε.toNNReal (univ : Set T) : ℕ∞)) := by
  refine ⟨80 * (8 + 4 * √(Real.log (1 + ∑ k ∈ Finset.range ⌈2 * c⌉₊, 2 * Real.exp (4 ^ k)))),
    fun n hn => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ k, Real.exp (4 ^ k) ≤ N k ∧ (N k : ℝ) ≤ 2 * Real.exp (4 ^ k) :=
    ⟨fun k => ⌈Real.exp (4 ^ k)⌉₊, fun k => ⟨Nat.le_ceil _, by
      linarith [Nat.ceil_lt_add_one (Real.exp_pos (4 ^ k)).le,
        Real.one_le_exp (show (0 : ℝ) ≤ 4 ^ k by positivity)]⟩⟩
  let T := Σ k : Fin n, Fin (N k)
  let e := EuclideanSpace.basisFun (Fin n ⊕ T) ℝ
  let v (t : T) : EuclideanSpace ℝ (Fin n ⊕ T) :=
    e (.inl t.1) + (2⁻¹ : ℝ) ^ (t.1 : ℕ) • e (.inr t)
  let _ : PseudoMetricSpace T := PseudoMetricSpace.induced v inferInstance
  have hX := isGaussianProcess_inner_stdGaussian v
  have h0 (t : T) := integral_strongDual_stdGaussian (innerSL ℝ (v t))
  have hd (s t : T) : dist s t = canonicalDist (fun t g => ⟪v t, g⟫) (stdGaussian _) s t :=
    (canonicalDist_inner_stdGaussian (v s) (v t)).symm.trans
      (TauCeti.canonicalDist_comp (fun u g => ⟪u, g⟫) _ v s t).symm
  have hcard (k : ℕ) (hk : k < n) : Finset.card {t : T | (t.1 : ℕ) = k} = N k := by
    have e : ({t : T | (t.1 : ℕ) = k} : Finset T) =
        (Finset.univ : Finset (Fin (N k))).map
          ⟨Sigma.mk (⟨k, hk⟩ : Fin n), sigma_mk_injective⟩ := by
      ext ⟨⟨i, hi⟩, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine ⟨fun h => ?_, fun ⟨a, ha⟩ => (congrArg (fun t : T => (t.1 : ℕ)) ha).symm⟩
      subst h
      exact ⟨j, rfl⟩
    rw [e, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsq (s t : T) (hst : s ≠ t) : dist s t ^ 2 = (if (s.1 : ℕ) = t.1 then 0 else 2) +
      (((2⁻¹ : ℝ) ^ (s.1 : ℕ)) ^ 2 + ((2⁻¹ : ℝ) ^ (t.1 : ℕ)) ^ 2) := by
    have h := dist_sq_of_orthonormal e.orthonormal Sigma.fst
      (fun t : T => (2⁻¹ : ℝ) ^ (t.1 : ℕ)) hst
    simp only [Fin.val_inj]
    exact h
  have hle (k : ℕ) : (Finset.card {t : T | (t.1 : ℕ) = k} : ℝ) ≤ 2 * Real.exp (4 ^ k) := by
    rcases lt_or_ge k n with hk | hk
    · rw [hcard k hk]
      exact (hN k).2
    · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => by
        have := t.1.isLt
        omega), Nat.cast_zero]
      positivity
  have h := cluster_bounds hX h0 hd hsq hn (fun t => t.1.isLt) hle
    (fun k hk => by rw [hcard k hk]; exact (hN k).1) hc rfl
  exact ⟨T, _, inferInstance, _, _, _, _, hX, h0, hd, h⟩

end ProbabilityTheory

end
