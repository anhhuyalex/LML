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

For the channel `Y_k = √(b_k + lam c_k) u_k(ξ) + z_k` with `b_k, c_k ≥ 0` the derivative of the free
entropy in `lam` is `∑ k, c_k E ⟨u_k⟩² / 2`, where `⟨u_k⟩` is the posterior mean. So the
signal-to-noise ratios move along a half-line on which none of them decreases. The features `u_k`
have finite second moments and need not be bounded.

For bounded features this is an interpolation argument (`SeparableMMSE.lean`). The general case does
not differentiate under the integral sign. For truncated features the free entropy is above its
tangents. Both the free entropy and the candidate `∑ k, c_k E ⟨u_k⟩² / 2` for the derivative
converge when the truncation is removed, so the free entropy has the corresponding supporting lines.
The candidate is continuous in `lam`, and a continuous choice of supporting slopes is the
derivative.

## Main results

* `ProbabilityTheory.separableFreeEntropy_add_mul_sub_le`: the supporting lines.
* `ProbabilityTheory.hasDerivAt_separableFreeEntropy_sqrt`: the I-MMSE theorem.
* `ProbabilityTheory.convexOn_separableFreeEntropy_sqrt`: convexity of the free entropy.
* `ProbabilityTheory.separableFreeEntropy_sqrt_sub_mem_Icc`: the free entropy is nondecreasing and
  Lipschitz in the signal-to-noise ratios.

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

variable [StandardBorelSpace α] [Nonempty α]

/-- The derivative of the free entropy of a separable channel is continuous in the strengths, and it
is the limit of its values for truncated features. This is the common statement, with strengths
`a i k` and features `v i k`. -/
private theorem tendsto_sum_integral_sq_separableMean {T : Type*} {l : Filter T}
    [l.IsCountablyGenerated] (hu : ∀ k, Measurable (u k)) (h2 : ∀ k, MemLp (u k) 2 ν) (c : K → ℝ)
    {v : T → K → α → ℝ} (hv : ∀ i k, Measurable (v i k)) (hvb : ∀ i k x, |v i k x| ≤ |u k x|)
    (hvu : ∀ k x, Tendsto (fun i => v i k x) l (𝓝 (u k x))) {a : T → K → ℝ} {a₀ : K → ℝ}
    (ha : ∀ k, Tendsto (fun i => a i k) l (𝓝 (a₀ k))) :
    Tendsto (fun i => ∑ k, c k / 2 * ∫ p, separableMean ν (a i) (v i) p.1 p.2 k ^ 2
          ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) l
      (𝓝 (∑ k, c k / 2 * ∫ p, separableMean ν a₀ u p.1 p.2 k ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1))) := by
  simp only [separableMean_def]
  exact tendsto_finsetSum _ fun k _ => (tendsto_integral_sq_integral_separablePosterior hu hv
    (fun i => hv i k) (hu k) (h2 k) (fun i => hvb i k) ha hvu (hvu k)).const_mul _

variable {b c : K → ℝ} {lam s : ℝ}

/-- The supporting lines for bounded features, at positive parameters. -/
private theorem separableFreeEntropy_add_mul_sub_le_of_abs_le (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B) (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k)
    (hlam : 0 < lam) (hs : 0 < s) :
    separableFreeEntropy ν (fun k => √(b k + lam * c k)) u +
        (∑ k, c k / 2 * ∫ p, separableMean ν (fun k => √(b k + lam * c k)) u p.1 p.2 k ^ 2
          ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) * (s - lam) ≤
      separableFreeEntropy ν (fun k => √(b k + s * c k)) u := by
  have hd {r : ℝ} (hr : 0 < r) :
      HasDerivAt (fun t => separableFreeEntropy ν (fun k => √(b k + t * c k)) u)
        (∑ k, c k / 2 * ∫ p, separableMean ν (fun k => √(b k + r * c k)) u p.1 p.2 k ^ 2
          ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) r := by
    have h := hasDerivAt_separableFreeEntropy_sqrt_add_mul (ν := ν) hu hB hub
      (s := fun k => b k + r * c k) (s' := c) fun k hk =>
        add_pos_of_nonneg_of_pos (hb k) (mul_pos hr ((hc k).lt_of_ne' hk))
    refine ((h.comp_of_eq r ((hasDerivAt_id' r).sub_const r) (sub_self r).symm).congr_deriv
      (mul_one _)).congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp only [Function.comp_apply, add_assoc, ← add_mul, add_sub_cancel]
  refine ConvexOn.add_mul_sub_le_of_hasDerivWithinAt (S := Ioi 0) ?_ hlam hs
    (hd hlam).hasDerivWithinAt
  refine MonotoneOn.convexOn_of_hasDerivAt (convex_Ioi 0) isOpen_Ioi (fun _ hr => hd hr)
    fun x _ y _ hxy => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
      (div_nonneg (hc k) zero_le_two)
  refine integral_sq_separableMean_mono hu (fun j => ?_) (hu k)
    (.of_bound (hu k).aestronglyMeasurable B (ae_of_all _ (hub k)))
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_right hxy (hc j)) _)

/-- **Supporting lines of the free entropy** of the channel `Y_k = √(b_k + s c_k) u_k(ξ) + z_k` with
square-integrable features and `b_k, c_k ≥ 0`, as a function of `s ≥ 0`. The slope at `lam ≥ 0` is
`∑ k, c_k E ⟨u_k⟩² / 2`. -/
theorem separableFreeEntropy_add_mul_sub_le (hu : ∀ k, Measurable (u k))
    (h2 : ∀ k, MemLp (u k) 2 ν) (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k) (hlam : 0 ≤ lam)
    (hs : 0 ≤ s) :
    separableFreeEntropy ν (fun k => √(b k + lam * c k)) u +
        (∑ k, c k / 2 * ∫ p, separableMean ν (fun k => √(b k + lam * c k)) u p.1 p.2 k ^ 2
          ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) * (s - lam) ≤
      separableFreeEntropy ν (fun k => √(b k + s * c k)) u := by
  -- truncate the features to `[-n, n]` and move both parameters to `lam + 1 / (n + 1)` and
  -- `s + 1 / (n + 1)`
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := Nat.one_div_pos_of_nat
  have hlim (t : ℝ) : Tendsto (fun n => t + ε n) atTop (𝓝 t) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
  have ha (t : ℝ) (k : K) : Tendsto (fun n => √(b k + (t + ε n) * c k)) atTop
      (𝓝 √(b k + t * c k)) := (((hlim t).mul_const (c k)).const_add (b k)).sqrt
  have hm (n : ℕ) (k : K) : Measurable fun x => max (-(n : ℝ)) (min n (u k x)) := by fun_prop
  have hle (n : ℕ) (k : K) (x : α) : |max (-(n : ℝ)) (min n (u k x))| ≤ |u k x| :=
    TauCeti.abs_max_min_le_abs n.cast_nonneg _
  have hF (t : ℝ) := tendsto_separableFreeEntropy hu h2 hm
    (fun n k => (h2 k).mono (hm n k).aestronglyMeasurable (ae_of_all _ (hle n k))) (ha t)
    fun k => tendsto_integral_sq_sub_truncation_comp (hu k) (h2 k)
  have hslope := tendsto_sum_integral_sq_separableMean hu h2 c hm hle (fun k x =>
    tendsto_nhds_of_eventually_eq (tendsto_natCast_atTop_atTop.eventually
      (eventually_max_neg_min_left_eq_self (u k x)))) (ha lam)
  refine le_of_tendsto_of_tendsto' ((hF lam).add (hslope.mul ((hlim s).sub (hlim lam)))) (hF s)
    fun n => ?_
  exact separableFreeEntropy_add_mul_sub_le_of_abs_le (hm n) n.cast_nonneg
    (fun k x => abs_max_neg_min_left_le n.cast_nonneg _) hb hc
    (add_pos_of_nonneg_of_pos hlam (hε n)) (add_pos_of_nonneg_of_pos hs (hε n))

/-- **I-MMSE for a separable channel**: at strengths `√(b_k + lam c_k)` with `b_k, c_k ≥ 0`, the
derivative in `lam` of the free entropy is `∑ k, c_k E ⟨u_k⟩² / 2`. The features are
square-integrable. -/
theorem hasDerivAt_separableFreeEntropy_sqrt (hu : ∀ k, Measurable (u k))
    (h2 : ∀ k, MemLp (u k) 2 ν) (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k) (hlam : 0 < lam) :
    HasDerivAt (fun s => separableFreeEntropy ν (fun k => √(b k + s * c k)) u)
      (∑ k, c k / 2 * ∫ p, separableMean ν (fun k => √(b k + lam * c k)) u p.1 p.2 k ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) lam :=
  hasDerivAt_of_continuousAt_of_le (Ici_mem_nhds hlam)
    (g := fun r => ∑ k, c k / 2 * ∫ p, separableMean ν (fun k => √(b k + r * c k)) u p.1 p.2 k ^ 2
      ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1))
    (fun _ hy _ hz => separableFreeEntropy_add_mul_sub_le hu h2 hb hc hy hz)
    (tendsto_sum_integral_sq_separableMean hu h2 c (fun _ => hu) (fun _ _ _ => le_rfl)
      (fun _ _ => tendsto_const_nhds) fun k => ((tendsto_id.mul_const (c k)).const_add (b k)).sqrt)

/-- **Convexity of the free entropy in the signal-to-noise ratio** of a separable channel with
square-integrable features, along every half-line `b + lam c` with `b_k, c_k ≥ 0`. -/
theorem convexOn_separableFreeEntropy_sqrt (hu : ∀ k, Measurable (u k))
    (h2 : ∀ k, MemLp (u k) 2 ν) (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k) :
    ConvexOn ℝ (Ici 0) fun lam => separableFreeEntropy ν (fun k => √(b k + lam * c k)) u :=
  convexOn_of_forall_exists_add_mul_sub_le (convex_Ici 0) fun _ hm =>
    ⟨_, fun _ hx => separableFreeEntropy_add_mul_sub_le hu h2 hb hc hm hx⟩

/-- **The free entropy is nondecreasing and Lipschitz in the signal-to-noise ratios.** If
`0 ≤ t k ≤ t' k`, then the free entropy at the strengths `√(t' k)` minus the one at `√(t k)` lies
between zero and `∑ k, (t' k - t k) * E u_k² / 2`. -/
theorem separableFreeEntropy_sqrt_sub_mem_Icc (hu : ∀ k, Measurable (u k))
    (h2 : ∀ k, MemLp (u k) 2 ν) {t t' : K → ℝ} (ht : ∀ k, 0 ≤ t k) (htt : ∀ k, t k ≤ t' k) :
    separableFreeEntropy ν (fun k => √(t' k)) u - separableFreeEntropy ν (fun k => √(t k)) u ∈
      Icc 0 (∑ k, (t' k - t k) / 2 * ∫ x, u k x ^ 2 ∂ν) := by
  have hc (k : K) : 0 ≤ t' k - t k := sub_nonneg.2 (htt k)
  have h0 := separableFreeEntropy_add_mul_sub_le hu h2 ht hc le_rfl zero_le_one
  have h1 := separableFreeEntropy_add_mul_sub_le hu h2 ht hc zero_le_one le_rfl
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel, sub_zero, mul_one, zero_sub,
    mul_neg] at h0 h1
  have hq (a : K → ℝ) (k : K) := integral_sq_integral_separablePosterior_le hu (hu k) (h2 k) a
  simp only [← separableMean_def] at hq
  have hup := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hq (fun k => √(t' k)) k) (div_nonneg (hc k) zero_le_two)
  have hlow : 0 ≤ ∑ k, (t' k - t k) / 2 * ∫ p, separableMean ν (fun k => √(t k)) u p.1 p.2 k ^ 2
      ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (hc k) zero_le_two)
      (integral_nonneg fun _ => sq_nonneg _)
  exact ⟨by linarith only [h0, hlow], by linarith only [h1, hup]⟩

end ProbabilityTheory
