/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.Distributions.Gaussian.Width
public import TauCeti.Probability.RandomField.CanonicalDist
import LeanMachineLearning.ForMathlib.Analysis.Convex.AdmissiblePartitionsConvexHull
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MajorizingMeasure
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.StandardGaussianOperator
import LeanMachineLearning.ForMathlib.Probability.Moments.GenericChaining
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.AdmissiblePartitions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.RandomField.GaussianField.Dudley

/-!
# The Gaussian width and convex hulls of sequences

Let `T` be a bounded subset of a Euclidean space. If `T` is contained in the closed convex hull of a
sequence `z k` which converges to a point `s` at the rate `a / √(log k)`, then a union bound shows
that the Gaussian width of `T` is at most a constant times `a`. The majorizing measure theorem
gives the converse: such a sequence exists with `a` a constant times the Gaussian width.

The points of the sequence are the rescaled links `π_{n+1}(t) - π_n(t)` of the chaining argument for
the admissible partitions of `T`; see `Metric.exists_range_subset_closure_convexHull`, which holds
in every normed space.

## Main results

* `ProbabilityTheory.lintegral_iSup_ofReal_le_of_mul_sqrt_log_le`: the union bound, for a sequence
  of sub-Gaussian variables.
* `ProbabilityTheory.expectedSup_range_le_of_dist_mul_sqrt_log_le`: the union bound, for centred
  processes with sub-Gaussian increments.
* `ProbabilityTheory.expectedSup_inner_stdGaussian`: the Gaussian width as an expected supremum.
* `ProbabilityTheory.IsGaussianProcess.exists_seq_range_subset_closure_convexHull`: the sequence for
  any centred Gaussian process and any map of its index space to a normed space.
* `ProbabilityTheory.gaussianWidth_le_of_subset_closure_convexHull` and
  `ProbabilityTheory.exists_seq_subset_closure_convexHull`: the characterization of the width.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Lemma 6.31, Corollary 6.32 and Theorem 6.33.
* M. Talagrand, *Upper and Lower Bounds for Stochastic Processes*, second edition, Springer, 2021,
  Chapter 2.
-/

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

public section

namespace ProbabilityTheory

/-- The total weight of the levels `2 √(log (k + 2))` in the union bound. -/
private lemma tsum_exp_sqrt_log_le {b : ℕ → ℝ≥0}
    (hb : ∀ k, (b k : ℝ) = 2 * √(Real.log ((k + 2 : ℕ) : ℝ))) :
    ENNReal.ofReal √(Real.pi / 2) * ∑' k, ENNReal.ofReal (Real.exp (-(b k : ℝ) ^ 2 / 2)) ≤ 1 := by
  have hterm (k : ℕ) : Real.exp (-(b k : ℝ) ^ 2 / 2) = 1 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
    rw [hb, exp_neg_sq_two_mul_sqrt_log_div_two (Nat.succ_ne_zero _), one_div]
  have h := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
  simp only [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h.summable, h.tsum_eq,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_le_one]
  have h1 : √(Real.pi / 2) ≤ 1.3 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  have h2 : Real.pi ^ 2 / 6 - ∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ 2 ≤ 0.66 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc _ ≤ √(Real.pi / 2) * 0.66 := by gcongr
    _ ≤ 1.3 * 0.66 := by gcongr
    _ ≤ 1 := by norm_num

private lemma le_two_mul_of_mul_sqrt_log_le {d a : ℝ} (hd : 0 ≤ d) {k : ℕ}
    (h : d * √(Real.log ((k + 2 : ℕ) : ℝ)) ≤ a) : d ≤ 2 * a := by
  have h1 : (1 / 2 : ℝ) ≤ √(Real.log ((k + 2 : ℕ) : ℝ)) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (Real.log_le_log two_pos
      (by exact_mod_cast Nat.le_add_left 2 k)))
    linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h1 hd]

section Sequence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The largest value of a sequence of sub-Gaussian variables with logarithmic decay.** If the
variance proxies `σ k ^ 2` satisfy `σ k √(log (k + 2)) ≤ a`, then `E sup_k (Y k)₊ ≤ 4 a`. No
independence is assumed. -/
theorem lintegral_iSup_ofReal_le_of_mul_sqrt_log_le {Y : ℕ → Ω → ℝ} {σ : ℕ → ℝ≥0}
    (h : ∀ k, HasSubgaussianMGF (Y k) (σ k ^ 2) μ) {a : ℝ}
    (hσ : ∀ k, σ k * √(Real.log ((k + 2 : ℕ) : ℝ)) ≤ a) :
    ∫⁻ ω, ⨆ k, ENNReal.ofReal (Y k ω) ∂μ ≤ ENNReal.ofReal (4 * a) := by
  have ha : 0 ≤ a := (mul_nonneg (σ 0).coe_nonneg (Real.sqrt_nonneg _)).trans (hσ 0)
  set b : ℕ → ℝ≥0 := fun k => ⟨2 * √(Real.log ((k + 2 : ℕ) : ℝ)), by positivity⟩
  have key := lintegral_iSup_ofReal_sum_le h (fun k : ℕ => {k}) b
  simp only [Finset.sum_singleton] at key
  calc _ ≤ ENNReal.ofReal (2 * a) + ENNReal.ofReal (2 * a) * 1 := by
        refine key.trans (add_le_add (iSup_le fun k => ?_) (mul_le_mul' (iSup_le fun k => ?_)
          (tsum_exp_sqrt_log_le fun k => rfl)))
        · rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ((σ k * b k : ℝ≥0) : ℝ) = 2 * (σ k * √(Real.log ((k + 2 : ℕ) : ℝ))) :=
            (NNReal.coe_mul _ _).trans (mul_left_comm _ _ _)
          rw [h1]
          linarith [hσ k]
        · rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal
            (le_two_mul_of_mul_sqrt_log_le (σ k).coe_nonneg (hσ k))
    _ = _ := by
        rw [mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- The expected supremum of a sequence of sub-Gaussian variables with logarithmic decay. -/
theorem expectedSup_univ_le_of_mul_sqrt_log_le {Y : ℕ → Ω → ℝ} {σ : ℕ → ℝ≥0}
    (h : ∀ k, HasSubgaussianMGF (Y k) (σ k ^ 2) μ) {a : ℝ}
    (hσ : ∀ k, σ k * √(Real.log ((k + 2 : ℕ) : ℝ)) ≤ a) :
    expectedSup Y μ univ ≤ ENNReal.ofReal (4 * a) := by
  refine iSup₂_le fun F hF => iSup_le fun _ => ?_
  refine (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
    (lintegral_mono fun ω => ?_)).trans (lintegral_iSup_ofReal_le_of_mul_sqrt_log_le h hσ)
  obtain ⟨k, _, hk⟩ := F.exists_mem_eq_sup' hF fun k => Y k ω
  rw [hk]
  exact le_iSup (fun k => ENNReal.ofReal (Y k ω)) k

/-- **The expected supremum along a convergent sequence** (van Handel, Lemma 6.31): if the points
`z k` converge to `s` at the rate `a / √(log (k + 2))`, then the expected supremum over these points
of a centred process with sub-Gaussian increments is at most `4 a`. -/
theorem expectedSup_range_le_of_dist_mul_sqrt_log_le {T : Type*} [PseudoMetricSpace T]
    {X : T → Ω → ℝ} (h : ∀ s t, HasSubgaussianMGF (fun ω => X s ω - X t ω) (nnDist s t ^ 2) μ)
    {z : ℕ → T} {s : T} (h0 : ∫ ω, X s ω ∂μ = 0) {a : ℝ}
    (hz : ∀ k, dist (z k) s * √(Real.log ((k + 2 : ℕ) : ℝ)) ≤ a) :
    expectedSup X μ (range z) ≤ ENNReal.ofReal (4 * a) := by
  refine iSup₂_le fun F hF => iSup_le fun hFz => ?_
  refine (ofReal_integral_sup'_le_lintegral_iSup_sub hF (fun t _ => (h t s).integrable) h0).trans ?_
  refine (lintegral_mono fun ω => iSup₂_le fun t ht => ?_).trans
    (lintegral_iSup_ofReal_le_of_mul_sqrt_log_le (fun k => h (z k) s) hz)
  obtain ⟨k, rfl⟩ := hFz ht
  exact le_iSup (fun k => ENNReal.ofReal (X (z k) ω - X s ω)) k

end Sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian width of a bounded set is the expected supremum of the Gaussian process of the
inner products with a standard Gaussian vector. -/
theorem expectedSup_inner_stdGaussian {K : Set E} (hK : Bornology.IsBounded K) :
    expectedSup (fun u g : E => ⟪u, g⟫) (stdGaussian E) K = ENNReal.ofReal K.gaussianWidth := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · rw [gaussianWidth_empty, ENNReal.ofReal_zero, ← nonpos_iff_eq_zero, expectedSup_def]
    refine iSup₂_le fun F hF => iSup_le fun h => ?_
    obtain ⟨t, ht⟩ := hF
    exact absurd (h ht) (notMem_empty t)
  have hint (u : E) : Integrable (fun g : E => ⟪u, g⟫) (stdGaussian E) :=
    (innerSL ℝ u).integrable_comp IsGaussian.integrable_id
  have hbdd (g : E) : BddAbove ((fun x => ⟪x, g⟫) '' K) := (hK.image_inner g).bddAbove
  refine le_antisymm (iSup₂_le fun F hF => iSup_le fun hFK => ?_) ?_
  · obtain ⟨R, hR⟩ := hK.exists_norm_le
    have hsupp : Integrable K.realSupportFunction (stdGaussian E) := by
      refine (IsGaussian.integrable_id.norm.const_mul R).mono'
        (continuous_realSupportFunction hK).aestronglyMeasurable (.of_forall fun g => ?_)
      have hle (x : E) (hx : x ∈ K) : |⟪x, g⟫| ≤ R * ‖g‖ :=
        (abs_real_inner_le_norm _ _).trans (by gcongr; exact hR x hx)
      obtain ⟨x, hx⟩ := hne
      exact abs_le.2 ⟨(abs_le.1 (hle x hx)).1.trans (le_realSupportFunction hx (hbdd g)),
        (realSupportFunction_le_iff ⟨x, hx⟩ (hbdd g)).2 fun y hy => (abs_le.1 (hle y hy)).2⟩
    rw [gaussianWidth_eq_integral_realSupportFunction]
    exact ENNReal.ofReal_le_ofReal (integral_mono (integrable_finset_sup' hF fun u _ => hint u)
      hsupp fun g => Finset.sup'_le _ _ fun u hu => le_realSupportFunction (hFK hu) (hbdd g))
  · have : Nonempty K := hne.to_subtype
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq K
    refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp
      (hu.tendsto_integral_sup'_inner_gaussianWidth hK)) fun k => ?_
    classical
    refine le_iSup₂_of_le (Finset.univ.image fun i : Fin (k + 1) => (u i : E))
      (Finset.univ_nonempty.image _) (le_iSup_of_le ?_ (le_of_eq ?_))
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact Subtype.coe_prop _
    · simp only [Finset.sup'_image, Function.comp_def]

/-- The canonical distance of the inner products with a standard Gaussian vector is the
Euclidean distance. -/
theorem canonicalDist_inner_stdGaussian (s t : E) :
    TauCeti.canonicalDist (fun u g : E => ⟪u, g⟫) (stdGaussian E) s t = dist s t := by
  have h (u : E) : ∫ g : E, ⟪u, g⟫ ∂stdGaussian E = 0 :=
    integral_strongDual_stdGaussian (innerSL ℝ u)
  have h1 : ∫ g : E, (⟪s, g⟫ - ⟪t, g⟫) ^ 2 ∂stdGaussian E = ‖s - t‖ ^ 2 := by
    have h2 := TauCeti.Probability.covariance_inner_stdGaussian (s - t) (s - t)
    rw [covariance_eq_sub (by exact IsGaussian.memLp_two_id.const_inner _)
      (by exact IsGaussian.memLp_two_id.const_inner _), h, real_inner_self_eq_norm_sq] at h2
    simp only [mul_zero, sub_zero] at h2
    rw [← h2]
    exact integral_congr_ae (.of_forall fun g => by simp [inner_sub_left, sq])
  rw [TauCeti.canonicalDist_def, h1, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

/-- The inner products with a standard Gaussian vector are a Gaussian process. -/
theorem isGaussianProcess_inner_stdGaussian {ι : Type*} (f : ι → E) :
    IsGaussianProcess (fun i (g : E) => ⟪f i, g⟫) (stdGaussian E) := by
  simpa using isGaussianProcess_strongDual (μ := stdGaussian E) fun i => innerSL ℝ (f i)

/-- The increments of the Gaussian process of the inner products are sub-Gaussian for the distance
of the index space. -/
theorem hasSubgaussianMGF_inner_sub_stdGaussian (u v : E) :
    HasSubgaussianMGF (fun g : E => ⟪u, g⟫ - ⟪v, g⟫) (nnDist u v ^ 2) (stdGaussian E) := by
  have h := (isGaussianProcess_inner_stdGaussian (id : E → E)).hasSubgaussianMGF_fun_sub
    (s := u) (t := v) ((integral_strongDual_stdGaussian (innerSL ℝ u)).trans
      (integral_strongDual_stdGaussian (innerSL ℝ v)).symm)
  simp only [id] at h
  rwa [canonicalDist_inner_stdGaussian, ← coe_nnDist, ← NNReal.coe_pow, Real.toNNReal_coe] at h

/-- **The Gaussian width of convex hulls of convergent sequences** (van Handel, Corollary 6.32): if
`T` is contained in the closed convex hull of a sequence which converges to `s` at the rate
`a / √(log (k + 2))`, then its Gaussian width is at most `4 a`. -/
theorem gaussianWidth_le_of_subset_closure_convexHull {T : Set E} {z : ℕ → E} {s : E} {a : ℝ}
    (hz : ∀ k, ‖z k - s‖ * √(Real.log ((k + 2 : ℕ) : ℝ)) ≤ a)
    (hT : T ⊆ closure (convexHull ℝ (range z))) : T.gaussianWidth ≤ 4 * a := by
  have ha : 0 ≤ a := (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).trans (hz 0)
  have hb : Bornology.IsBounded (range z) := by
    refine (Metric.isBounded_closedBall (x := s) (r := 2 * a)).subset
      (range_subset_iff.2 fun k => ?_)
    exact mem_closedBall_iff_norm.2 (le_two_mul_of_mul_sqrt_log_le (norm_nonneg _) (hz k))
  have hbc : Bornology.IsBounded (closure (convexHull ℝ (range z))) :=
    (isBounded_convexHull.2 hb).closure
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  calc ENNReal.ofReal T.gaussianWidth
      ≤ ENNReal.ofReal (closure (convexHull ℝ (range z))).gaussianWidth := by
        rw [← expectedSup_inner_stdGaussian (hbc.subset hT), ← expectedSup_inner_stdGaussian hbc]
        exact expectedSup_mono hT
    _ = expectedSup (fun u g : E => ⟪u, g⟫) (stdGaussian E) (range z) := by
        rw [gaussianWidth_closure, gaussianWidth_convexHull, expectedSup_inner_stdGaussian hb]
    _ ≤ _ := expectedSup_range_le_of_dist_mul_sqrt_log_le hasSubgaussianMGF_inner_sub_stdGaussian
        (integral_strongDual_stdGaussian (innerSL ℝ s)) fun k => by
          rw [dist_eq_norm]
          exact hz k

/-- **Convex hulls and Gaussian processes** (van Handel, Theorem 6.33, for any Gaussian process):
let `X` be a centred Gaussian process on `T` with finite expected supremum, and let `x` be a map
from `T` to a normed space which does not increase the canonical distance. Then the range of `x` is
contained in the closed convex hull of a sequence which converges to a given point `x t₀` of the
range at the rate `C E sup X / √(log (k + 2))`, with a universal constant `C`. -/
theorem IsGaussianProcess.exists_seq_range_subset_closure_convexHull {Ω T V : Type*}
    [PseudoMetricSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    (hd : ∀ s t, dist s t = TauCeti.canonicalDist X P s t) (hfin : expectedSup X P univ ≠ ∞)
    {x : T → V} (hx : LipschitzWith 1 x) (t₀ : T) :
    ∃ z : ℕ → V, (∀ k, ‖z k - x t₀‖ * √(Real.log ((k + 2 : ℕ) : ℝ)) ≤
        62000 * (expectedSup X P univ).toReal) ∧
      range x ⊆ closure (convexHull ℝ (range z)) := by
  obtain ⟨p, hp, hpr, hpt⟩ := hX.exists_admissible_partitions_le_expectedSup h0 hd
  set M : ℝ≥0 := 12400 * (expectedSup X P univ).toNNReal with hM
  have hMe : (M : ℝ≥0∞) = 12400 * expectedSup X P univ := by
    rw [hM, ENNReal.coe_mul, ENNReal.coe_toNNReal hfin, ENNReal.coe_ofNat]
  have hdist (t : T) : ‖x t - x t₀‖ ≤ M := by
    have h1 := (Metric.edist_le_two_mul_chainingFunctional (1 / 4) t t₀).trans
      (mul_le_mul_right (hX.chainingFunctional_le_expectedSup h0 hd (by norm_num) le_rfl) 2)
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (32 + 64 / ((1 / 4 : ℝ≥0) : ℝ)) ≤ 12400 := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      norm_num
    rw [← mul_assoc] at h1
    have h3 := h1.trans ((mul_le_mul_left h2 _).trans_eq hMe.symm)
    rw [eDist_nnDist, ENNReal.coe_le_coe] at h3
    have h4 := hx.dist_le_mul t t₀
    rw [NNReal.coe_one, one_mul] at h4
    rw [← dist_eq_norm]
    exact h4.trans h3
  obtain ⟨z, hz, hzT⟩ := Metric.exists_range_subset_closure_convexHull
    (fun n t => Nat.lt_of_succ_lt (hp n t)) hpr (M := M)
    (fun t => (hpt t).trans_eq hMe.symm) hx hdist
  refine ⟨z, fun k => (hz k).trans (le_of_eq ?_), hzT⟩
  rw [hM, NNReal.coe_mul, NNReal.coe_ofNat, ENNReal.coe_toNNReal_eq_toReal]
  ring

/-- **The geometric characterization of the Gaussian width** (van Handel, Theorem 6.33): every
bounded set `T` is contained in the closed convex hull of a sequence which converges to a given
point `s` of `T` at the rate `C w(T) / √(log (k + 2))`, where `w(T)` is the Gaussian width and `C` a
universal constant. By `ProbabilityTheory.gaussianWidth_le_of_subset_closure_convexHull` this is
optimal up to the constant. -/
theorem exists_seq_subset_closure_convexHull {T : Set E} (hT : Bornology.IsBounded T) {s : E}
    (hs : s ∈ T) :
    ∃ z : ℕ → E, (∀ k, ‖z k - s‖ * √(Real.log ((k + 2 : ℕ) : ℝ)) ≤ 62000 * T.gaussianWidth) ∧
      T ⊆ closure (convexHull ℝ (range z)) := by
  have hw : expectedSup (fun (t : T) (g : E) => ⟪(t : E), g⟫) (stdGaussian E) univ =
      ENNReal.ofReal T.gaussianWidth := by
    rw [← expectedSup_inner_stdGaussian hT, ← expectedSup_image (X := fun u g : E => ⟪u, g⟫),
      image_univ, Subtype.range_coe]
  have h := (isGaussianProcess_inner_stdGaussian
    (Subtype.val : T → E)).exists_seq_range_subset_closure_convexHull
    (fun t => integral_strongDual_stdGaussian (innerSL ℝ (t : E))) (fun u v => by
      rw [Subtype.dist_eq, ← canonicalDist_inner_stdGaussian]
      simp only [TauCeti.canonicalDist_def]) (by simp [hw]) (LipschitzWith.subtypeVal T) ⟨s, hs⟩
  rwa [hw, ENNReal.toReal_ofReal (gaussianWidth_nonneg hT), Subtype.range_coe] at h

end ProbabilityTheory

end
