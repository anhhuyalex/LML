/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Analysis.Convex.QuadraticPerturbation
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.ContinuousSelection
import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.PriorComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparablePosteriorMoments
import TauCeti.Algebra.Order.Group.MinMax

/-!
# The I-MMSE theorem for a separable channel with square-integrable features

For the channel `Y_k = √lam c_k u_k(ξ) + z_k` the derivative of the free entropy in the
signal-to-noise ratio `lam` is `∑ k, c_k² E ⟨u_k⟩² / 2`, where `⟨u_k⟩` is the posterior mean. The
features `u_k` have finite second moments and need not be bounded.

For bounded features this is an interpolation argument (`SeparableMMSE.lean`). The general case does
not differentiate under the integral sign. For truncated features the free entropy is above its
tangents. Both the free entropy and the candidate `∑ k, c_k² E ⟨u_k⟩² / 2` for the derivative
converge when the truncation is removed, so the free entropy has the corresponding supporting lines.
The candidate is continuous in `lam`, and a continuous choice of supporting slopes is the
derivative.

## Main results

* `ProbabilityTheory.tendsto_separableFreeEntropy_truncation`: the free entropy of truncated
  features.
* `ProbabilityTheory.separableFreeEntropy_add_mul_sub_le`: the supporting lines.
* `ProbabilityTheory.hasDerivAt_separableFreeEntropy_sqrt`: the I-MMSE theorem.
* `ProbabilityTheory.convexOn_separableFreeEntropy_sqrt`: convexity of the free entropy.

## References

* D. Guo, S. Shamai and S. Verdú, *Mutual information and minimum mean-square error in Gaussian
  channels*, IEEE Trans. Inform. Theory 51 (2005).
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {α K : Type*} [MeasurableSpace α] [Fintype K] {ν : Measure α} [IsProbabilityMeasure ν]
  {u : K → α → ℝ}

omit [IsProbabilityMeasure ν] in
/-- The truncation of square-integrable functions to `[-n, n]` converges in mean square. -/
private theorem tendsto_integral_sq_sub_truncation_comp {f : α → ℝ} (hf : Measurable f)
    (h2 : MemLp f 2 ν) :
    Tendsto (fun n : ℕ => ∫ x, (f x - max (-(n : ℝ)) (min n (f x))) ^ 2 ∂ν) atTop (𝓝 0) := by
  have h := (tendsto_integral_sq_sub_truncation (ν := ν.map f)
    ((integrable_map_measure (by fun_prop) hf.aemeasurable).2 h2.integrable_sq)).comp
      tendsto_natCast_atTop_atTop
  refine h.congr fun n => ?_
  rw [Function.comp_apply, integral_map hf.aemeasurable (by fun_prop)]

/-- **The free entropy of truncated features converges** to the free entropy of the
square-integrable features `u_k`, when the truncation to `[-n, n]` is removed. -/
theorem tendsto_separableFreeEntropy_truncation (hu : ∀ k, Measurable (u k))
    (h2 : ∀ k, MemLp (u k) 2 ν) (a : K → ℝ) :
    Tendsto (fun n : ℕ => separableFreeEntropy ν a fun k x => max (-(n : ℝ)) (min n (u k x))) atTop
      (𝓝 (separableFreeEntropy ν a u)) := by
  have hm (n : ℕ) (k : K) : Measurable fun x => max (-(n : ℝ)) (min n (u k x)) := by fun_prop
  have hle (n : ℕ) (k : K) (x : α) : |max (-(n : ℝ)) (min n (u k x))| ≤ |u k x| :=
    TauCeti.abs_max_min_le_abs n.cast_nonneg _
  have hL (n : ℕ) (k : K) : MemLp (fun x => max (-(n : ℝ)) (min n (u k x))) 2 ν :=
    (h2 k).mono (hm n k).aestronglyMeasurable (ae_of_all _ (hle n k))
  exact tendsto_separableFreeEntropy hu h2 hm hL (fun _ => tendsto_const_nhds)
    fun k => tendsto_integral_sq_sub_truncation_comp (hu k) (h2 k)

variable [StandardBorelSpace α] [Nonempty α]

/-- The derivative of the free entropy of a separable channel is continuous in the signal-to-noise
ratio, and it is the limit of its values for truncated features. This is the common statement, with
strengths `√(t i) c_k` and features `v i k`. -/
private theorem tendsto_sum_integral_sq_separableMean {T : Type*} {l : Filter T}
    [l.IsCountablyGenerated] (hu : ∀ k, Measurable (u k)) (h2 : ∀ k, MemLp (u k) 2 ν) (c : K → ℝ)
    {v : T → K → α → ℝ} (hv : ∀ i k, Measurable (v i k)) (hvb : ∀ i k x, |v i k x| ≤ |u k x|)
    (hvu : ∀ k x, Tendsto (fun i => v i k x) l (𝓝 (u k x))) {t : T → ℝ} {lam : ℝ}
    (ht : Tendsto t l (𝓝 lam)) :
    Tendsto (fun i => ∑ k, c k ^ 2 / 2 *
        ∫ p, separableMean ν (fun k => √(t i) * c k) (v i) p.1 p.2 k ^ 2
          ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) l
      (𝓝 (∑ k, c k ^ 2 / 2 * ∫ p, separableMean ν (fun k => √lam * c k) u p.1 p.2 k ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1))) := by
  simp only [separableMean_def]
  exact tendsto_finsetSum _ fun k _ => (tendsto_integral_sq_integral_separablePosterior hu hv
    (fun i => hv i k) (hu k) (h2 k) (fun i => hvb i k) (fun j => ht.sqrt.mul_const (c j)) hvu
    (hvu k)).const_mul _

/-- The supporting lines at positive signal-to-noise ratios. -/
private theorem separableFreeEntropy_add_mul_sub_le_of_pos (hu : ∀ k, Measurable (u k))
    (h2 : ∀ k, MemLp (u k) 2 ν) {c : K → ℝ} (hc : ∀ k, 0 ≤ c k) {lam s : ℝ} (hlam : 0 < lam)
    (hs : 0 < s) :
    separableFreeEntropy ν (fun k => √lam * c k) u +
        (∑ k, c k ^ 2 / 2 * ∫ p, separableMean ν (fun k => √lam * c k) u p.1 p.2 k ^ 2
          ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) * (s - lam) ≤
      separableFreeEntropy ν (fun k => √s * c k) u := by
  have hm (n : ℕ) (k : K) : Measurable fun x => max (-(n : ℝ)) (min n (u k x)) := by fun_prop
  have hb (n : ℕ) (k : K) (x : α) : |max (-(n : ℝ)) (min n (u k x))| ≤ n :=
    abs_max_neg_min_left_le n.cast_nonneg _
  have hd (n : ℕ) {r : ℝ} (hr : 0 < r) :=
    hasDerivAt_separableFreeEntropy_sqrt_of_abs_le (ν := ν) (hm n) n.cast_nonneg (hb n) c hr
  have hconv (n : ℕ) : ConvexOn ℝ (Ioi 0) fun r =>
      separableFreeEntropy ν (fun k => √r * c k) fun k x => max (-(n : ℝ)) (min n (u k x)) := by
    refine MonotoneOn.convexOn_of_hasDerivAt (convex_Ioi 0) isOpen_Ioi (fun _ hr => hd n hr)
      fun x _ y _ hxy => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine integral_sq_separableMean_mono (hm n) (fun j => ?_) (hm n k)
      (.of_bound (hm n k).aestronglyMeasurable n (ae_of_all _ (hb n k)))
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hc j))]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxy) (hc j)
  have hslope := tendsto_sum_integral_sq_separableMean hu h2 c hm
    (fun n k x => TauCeti.abs_max_min_le_abs n.cast_nonneg _) (fun k x =>
      tendsto_nhds_of_eventually_eq (tendsto_natCast_atTop_atTop.eventually
        (eventually_max_neg_min_left_eq_self (u k x)))) (tendsto_const_nhds (x := lam))
  refine le_of_tendsto_of_tendsto' ((tendsto_separableFreeEntropy_truncation hu h2 _).add
    (hslope.mul_const (s - lam))) (tendsto_separableFreeEntropy_truncation hu h2 _) fun n => ?_
  exact (hconv n).add_mul_sub_le_of_hasDerivWithinAt hlam hs (hd n hlam).hasDerivWithinAt

/-- **Supporting lines of the free entropy** of the channel `Y_k = √s c_k u_k(ξ) + z_k` with
square-integrable features, as a function of `s ≥ 0`. The slope at `lam ≥ 0` is
`∑ k, c_k² E ⟨u_k⟩² / 2`. -/
theorem separableFreeEntropy_add_mul_sub_le (hu : ∀ k, Measurable (u k))
    (h2 : ∀ k, MemLp (u k) 2 ν) {c : K → ℝ} (hc : ∀ k, 0 ≤ c k) {lam s : ℝ} (hlam : 0 ≤ lam)
    (hs : 0 ≤ s) :
    separableFreeEntropy ν (fun k => √lam * c k) u +
        (∑ k, c k ^ 2 / 2 * ∫ p, separableMean ν (fun k => √lam * c k) u p.1 p.2 k ^ 2
          ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) * (s - lam) ≤
      separableFreeEntropy ν (fun k => √s * c k) u := by
  have hε (t : ℝ) : Tendsto (fun ε => t + ε) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_add t
  have hF (t : ℝ) := tendsto_separableFreeEntropy (v := fun _ : ℝ => u) hu h2 (fun _ => hu)
    (fun _ => h2) (fun k => (hε t).sqrt.mul_const (c k)) (by simp)
  refine le_of_tendsto_of_tendsto ((hF lam).add ((tendsto_sum_integral_sq_separableMean hu h2 c
    (fun _ => hu) (fun _ _ _ => le_rfl) (fun _ _ => tendsto_const_nhds) (hε lam)).mul
      ((hε s).sub (hε lam)))) (hF s) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε0
  exact separableFreeEntropy_add_mul_sub_le_of_pos hu h2 hc (add_pos_of_nonneg_of_pos hlam hε0)
    (add_pos_of_nonneg_of_pos hs hε0)

/-- **I-MMSE for a separable channel**: at strengths `√lam c_k`, the derivative in `lam` of the
free entropy is `∑_k c_k² E ⟨u_k⟩² / 2`. The features are square-integrable. -/
theorem hasDerivAt_separableFreeEntropy_sqrt (hu : ∀ k, Measurable (u k))
    (h2 : ∀ k, MemLp (u k) 2 ν) {c : K → ℝ} (hc : ∀ k, 0 ≤ c k) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun s => separableFreeEntropy ν (fun k => √s * c k) u)
      (∑ k, c k ^ 2 / 2 * ∫ p, separableMean ν (fun k => √lam * c k) u p.1 p.2 k ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) lam :=
  hasDerivAt_of_continuousAt_of_le (Ioi_mem_nhds hlam)
    (g := fun r => ∑ k, c k ^ 2 / 2 * ∫ p, separableMean ν (fun k => √r * c k) u p.1 p.2 k ^ 2
      ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1))
    (fun _ hy _ hz => separableFreeEntropy_add_mul_sub_le hu h2 hc (le_of_lt hy) (le_of_lt hz))
    (tendsto_sum_integral_sq_separableMean hu h2 c (fun _ => hu) (fun _ _ _ => le_rfl)
      (fun _ _ => tendsto_const_nhds) tendsto_id)

/-- **Convexity of the free entropy in the signal-to-noise ratio** of a separable channel with
square-integrable features. -/
theorem convexOn_separableFreeEntropy_sqrt (hu : ∀ k, Measurable (u k))
    (h2 : ∀ k, MemLp (u k) 2 ν) {c : K → ℝ} (hc : ∀ k, 0 ≤ c k) :
    ConvexOn ℝ (Ici 0) fun lam => separableFreeEntropy ν (fun k => √lam * c k) u :=
  convexOn_of_forall_exists_add_mul_sub_le (convex_Ici 0) fun _ hm =>
    ⟨_, fun _ hx => separableFreeEntropy_add_mul_sub_le hu h2 hc hm hx⟩

end ProbabilityTheory
