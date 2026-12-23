/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianMomentBound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.OverlapSideChannel
public import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexDerivativeVariance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Overlap concentration from a Gaussian side channel

A separable Gaussian channel with base observations `b_k w_k(ξ) + z_k` is perturbed by side
observations `√t v_j(ξ) + z'_j`, `j ∈ ι`. If the log-partition function has variance at most `V`
for `t` near `[s, 2 s]`, then the overlap `Q = ∑_j v_j(ξ) v_j(x)` of the side features
concentrates **on average over `t ∈ [s, 2 s]`**, with an explicit bound which is `o(N²)` when
`V = O(N)`, `N = card ι`.

The proof differentiates the log-partition function twice in `t`: after adding
`-B √t ∑_j |z'_j|` it is convex in `t`, its second derivative dominates the posterior variance of
the side-channel observable `L`, and
`ProbabilityTheory.intervalIntegral_integral_sq_deriv_sub_le` controls the fluctuations of its
first derivative. `ProbabilityTheory.quenchedPosterior_sq_sideOverlap_sub_le` turns the
concentration of `L` into that of `Q`.

## Main results

* `ProbabilityTheory.intervalIntegral_quenchedPosterior_sq_sideOverlap_sub_le`.

## References

* J. Barbier, *Overlap matrix concentration in optimal Bayesian inference*, Inf. Inference
  (2020), arXiv:1904.02808.
* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 9.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace ProbabilityTheory

variable {α K ι : Type*} [MeasurableSpace α] [Fintype K] [Fintype ι]
  {ν : Measure α} [IsProbabilityMeasure ν] {w : K → α → ℝ} {v : ι → α → ℝ} {b : K → ℝ} {B : ℝ}

/-- The energy of the channel with side channel of signal-to-noise ratio `t`. -/
private def sideEnergy (b : K → ℝ) (w : K → α → ℝ) (v : ι → α → ℝ) (t : ℝ)
    (p : α × (K ⊕ ι → ℝ)) (x : α) : ℝ :=
  ∑ k, (((Sum.elim b (fun _ => √t) k * Sum.elim w v k p.1) + p.2 k) *
    (Sum.elim b (fun _ => √t) k * Sum.elim w v k x) -
      (Sum.elim b (fun _ => √t) k * Sum.elim w v k x) ^ 2 / 2)

/-- The derivative in `t` of `sideEnergy`. -/
private def sideDrift (v : ι → α → ℝ) (t : ℝ) (p : α × (K ⊕ ι → ℝ)) (x : α) : ℝ :=
  ∑ j, (v j p.1 * v j x + p.2 (.inr j) * v j x / (2 * √t) - v j x ^ 2 / 2)

omit [MeasurableSpace α] in
private theorem hasDerivAt_sideEnergy {t : ℝ} (ht : 0 < t) (p : α × (K ⊕ ι → ℝ)) (x : α) :
    HasDerivAt (fun r => sideEnergy b w v r p x) (sideDrift v t p x) t := by
  have hsplit : (fun r => sideEnergy b w v r p x) =ᶠ[𝓝 t] fun r =>
      (∑ k, (((b k * w k p.1) + p.2 (.inl k)) * (b k * w k x) - (b k * w k x) ^ 2 / 2)) +
      ∑ j, (r * (v j p.1 * v j x) + √r * (p.2 (.inr j) * v j x) - r * (v j x ^ 2 / 2)) := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [sideEnergy, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := Real.mul_self_sqrt (le_of_lt (mem_Ioi.1 hr))
    linear_combination (v j p.1 * v j x - v j x ^ 2 / 2) * h
  refine HasDerivAt.congr_of_eventuallyEq ?_ hsplit
  refine HasDerivAt.const_add _ (HasDerivAt.fun_sum fun j _ => ?_)
  refine ((((hasDerivAt_id t).mul_const _).add ((Real.hasDerivAt_sqrt ht.ne').mul_const _)).sub
    ((hasDerivAt_id t).mul_const _)).congr_deriv ?_
  ring

omit [MeasurableSpace α] [Fintype K] in
private theorem hasDerivAt_sideDrift {t : ℝ} (ht : 0 < t) (p : α × (K ⊕ ι → ℝ)) (x : α) :
    HasDerivAt (fun r => sideDrift v r p x)
      (-(∑ j, p.2 (.inr j) * v j x) / (4 * t * √t)) t := by
  have hs : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have h : HasDerivAt (fun r => (2 * √r)⁻¹) (-(4 * t * √t)⁻¹) t := by
    refine (((Real.hasDerivAt_sqrt ht.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
      ).congr_deriv ?_
    have e := Real.mul_self_sqrt ht.le
    field_simp
    linear_combination (4 : ℝ) * e
  have hj (j : ι) : HasDerivAt
      (fun r => v j p.1 * v j x + p.2 (.inr j) * v j x / (2 * √r) - v j x ^ 2 / 2)
      (p.2 (.inr j) * v j x * -(4 * t * √t)⁻¹) t := by
    simpa only [div_eq_mul_inv] using
      ((h.const_mul (p.2 (.inr j) * v j x)).const_add (v j p.1 * v j x)).sub_const _
  refine (HasDerivAt.fun_sum fun j _ => hj j).congr_deriv ?_
  rw [← Finset.sum_mul]
  ring

/-! ### Bounds and measurability along the side channel -/

/-- The common bound `∑_j (3 B² / 2 + B |z_j| / (2 √t))` on the drift. -/
private def driftBound (B t : ℝ) (p : α × (K ⊕ ι → ℝ)) : ℝ :=
  ∑ j : ι, (3 * B ^ 2 / 2 + B * |p.2 (.inr j)| / (2 * √t))

omit [MeasurableSpace α] [Fintype K] in
private theorem abs_sideDrift_le (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) (t : ℝ)
    (p : α × (K ⊕ ι → ℝ)) (x : α) : |sideDrift v t p x| ≤ driftBound B t p := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 : |v j p.1 * v j x| ≤ B ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul (hvb _ _) (hvb _ _) (abs_nonneg _) hB
  have h2 : |p.2 (.inr j) * v j x / (2 * √t)| ≤ B * |p.2 (.inr j)| / (2 * √t) := by
    rw [abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * √t by positivity), mul_comm B]
    gcongr
    exact hvb _ _
  have h3 : |v j x ^ 2 / 2| ≤ B ^ 2 / 2 := by
    rw [abs_div, abs_two, abs_pow]; gcongr; exact hvb _ _
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans
    (le_of_eq ?_))
  ring

omit [MeasurableSpace α] [Fintype K] in
private theorem abs_drift_deriv_le (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {s r : ℝ} (hs : 0 < s)
    (hsr : s ≤ r) (p : α × (K ⊕ ι → ℝ)) (x : α) :
    |-(∑ j, p.2 (.inr j) * v j x) / (4 * r * √r)| ≤
      (∑ j, |p.2 (.inr j)| * B) / (4 * s * √s) := by
  have hr : 0 < r := hs.trans_le hsr
  have h := Real.sqrt_pos.2 hs
  rw [abs_div, abs_neg, abs_of_pos (mul_pos (by positivity : (0 : ℝ) < 4 * r)
    (Real.sqrt_pos.2 hr))]
  refine div_le_div₀ (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) hB) ?_
    (by positivity) ?_
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hvb _ _) (abs_nonneg _)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hsr (by norm_num))
      (Real.sqrt_le_sqrt hsr) h.le (by positivity)

omit [MeasurableSpace α] [Fintype K] in
private theorem driftBound_le_of_le (hB : 0 ≤ B) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (p : α × (K ⊕ ι → ℝ)) : driftBound B t p ≤ driftBound B s p := by
  have := Real.sqrt_pos.2 hs
  exact Finset.sum_le_sum fun j _ => by gcongr

private theorem memLp_noise (k : K ⊕ ι) :
    MemLp (fun p : α × (K ⊕ ι → ℝ) => |p.2 k|) 2
      (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)) := by
  have h : MemLp (fun z : K ⊕ ι → ℝ => z k) 2 (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : K ⊕ ι => gaussianReal 0 1) k)
  exact h.norm.comp_snd ν

private theorem memLp_driftBound (B t : ℝ) :
    MemLp (driftBound (α := α) (K := K) (ι := ι) B t) 2
      (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)) := by
  refine memLp_finsetSum _ fun j _ => (memLp_const _).add ?_
  refine ((memLp_noise (ν := ν) (.inr j)).const_mul (B / (2 * √t))).ae_eq (ae_of_all _ fun p => ?_)
  ring

omit [MeasurableSpace α] [Fintype ι] in
private theorem abs_sum_elim_le {t T : ℝ} (ht : t ≤ T) (k : K ⊕ ι) :
    |Sum.elim b (fun _ => √t) k| ≤ (∑ k, |b k|) + √T := by
  rcases k with k | j
  · exact (Finset.single_le_sum (fun i _ => abs_nonneg (b i)) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · rw [Sum.elim_inr, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt ht).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))

omit [Fintype K] in
private theorem measurable_sideDrift_joint (hv : ∀ j, Measurable (v j)) :
    Measurable fun q : (ℝ × (α × (K ⊕ ι → ℝ))) × α => sideDrift v q.1.1 q.1.2 q.2 := by
  refine Finset.measurable_sum _ fun j _ => ?_
  have h1 : Measurable fun q : (ℝ × (α × (K ⊕ ι → ℝ))) × α => v j q.2 :=
    (hv j).comp measurable_snd
  have h2 : Measurable fun q : (ℝ × (α × (K ⊕ ι → ℝ))) × α => v j q.1.2.1 :=
    (hv j).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have h3 : Measurable fun q : (ℝ × (α × (K ⊕ ι → ℝ))) × α => q.1.2.2 (.inr j) :=
    (measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact ((h2.mul h1).add ((h3.mul h1).div
    ((measurable_fst.comp measurable_fst).sqrt.const_mul 2))).sub ((h1.pow_const 2).div_const 2)

private theorem measurable_sideEnergy_joint (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) :
    Measurable fun q : (ℝ × (α × (K ⊕ ι → ℝ))) × α => sideEnergy b w v q.1.1 q.1.2 q.2 := by
  refine Finset.measurable_sum _ fun k _ => ?_
  have ha : Measurable fun q : (ℝ × (α × (K ⊕ ι → ℝ))) × α =>
      Sum.elim b (fun _ => √q.1.1) k := by
    rcases k with k | j
    · exact measurable_const
    · exact (measurable_fst.comp measurable_fst).sqrt
  have hu : Measurable (Sum.elim w v k) := by
    rcases k with k | j
    exacts [hw k, hv j]
  have h1 := ha.mul (hu.comp (g := Sum.elim w v k) (f := fun q :
    (ℝ × (α × (K ⊕ ι → ℝ))) × α => q.2) measurable_snd)
  have h2 := ha.mul (hu.comp (g := Sum.elim w v k) (f := fun q :
    (ℝ × (α × (K ⊕ ι → ℝ))) × α => q.1.2.1)
    (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have h3 : Measurable fun q : (ℝ × (α × (K ⊕ ι → ℝ))) × α => q.1.2.2 k :=
    (measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact ((h2.add h3).mul h1).sub ((h1.pow_const 2).div_const 2)

/-! ### The log-partition function and its first two derivatives -/

/-- The posterior at signal-to-noise ratio `t`. -/
local notation3 "ρ[" ν ", " b ", " w ", " v ", " t ", " p "]" =>
  Measure.tilted ν (sideEnergy b w v t p)

omit [IsProbabilityMeasure ν] in
private theorem separablePosterior_eq (t : ℝ) (p : α × (K ⊕ ι → ℝ)) :
    separablePosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v) p.1 p.2 =
      ρ[ν, b, w, v, t, p] := by
  rw [separablePosterior_def]
  rfl

omit [IsProbabilityMeasure ν] in
private theorem separableLogZ_eq (t : ℝ) (p : α × (K ⊕ ι → ℝ)) :
    separableLogZ ν (Sum.elim b fun _ => √t) (Sum.elim w v) p.1 p.2 =
      Real.log (∫ x, Real.exp (sideEnergy b w v t p x) ∂ν) := by
  rw [separableLogZ_def]
  rfl

omit [MeasurableSpace α] [Fintype K] in
private theorem sideDerivative_eq_neg_sideDrift {t : ℝ} (p : α × (K ⊕ ι → ℝ))
    (x : α) : sideDerivative (Finset.univ.map Function.Embedding.inr)
      (Sum.elim b fun _ => √t) (Sum.elim w v) p.1 p.2 x = -sideDrift v t p x := by
  rw [sideDerivative_def, Finset.sum_map, sideDrift, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.Embedding.inr_apply, Sum.elim_inr]
  ring

omit [MeasurableSpace α] in
private theorem abs_sideEnergy_le (hwb : ∀ k x, |w k x| ≤ B)
    (hvb : ∀ j x, |v j x| ≤ B) {t T : ℝ} (ht : t ≤ T) (p : α × (K ⊕ ι → ℝ)) (x : α) :
    |sideEnergy b w v t p x| ≤ ∑ k, ((((∑ k, |b k|) + √T) * B + |p.2 k|) *
      (((∑ k, |b k|) + √T) * B) + (((∑ k, |b k|) + √T) * B) ^ 2 / 2) := by
  set A := (∑ k, |b k|) + √T with hA
  have hub (k : K ⊕ ι) (y : α) : |Sum.elim w v k y| ≤ B := by
    rcases k with k | j
    exacts [hwb k y, hvb j y]
  have hf (k : K ⊕ ι) (y : α) : |Sum.elim b (fun _ => √t) k * Sum.elim w v k y| ≤ A * B := by
    have h := abs_sum_elim_le (b := b) (ι := ι) ht k
    rw [abs_mul]
    exact mul_le_mul h (hub k y) (abs_nonneg _) ((abs_nonneg _).trans h)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans (add_le_add (hf k p.1) le_rfl)) (hf k x)
      (abs_nonneg _) (add_nonneg ((abs_nonneg _).trans (hf k x)) (abs_nonneg _))
  · rw [abs_div, abs_two, abs_pow]
    gcongr
    exact hf k x

private theorem measurable_sideEnergy (hw : ∀ k, Measurable (w k)) (hv : ∀ j, Measurable (v j))
    (t : ℝ) (p : α × (K ⊕ ι → ℝ)) : Measurable (sideEnergy b w v t p) :=
  (measurable_sideEnergy_joint hw hv).comp
    ((measurable_const (a := (t, p))).prodMk measurable_id)

omit [Fintype K] in
private theorem measurable_sideDrift (hv : ∀ j, Measurable (v j)) (t : ℝ)
    (p : α × (K ⊕ ι → ℝ)) : Measurable (sideDrift v t p) :=
  (measurable_sideDrift_joint (K := K) hv).comp
    ((measurable_const (a := (t, p))).prodMk measurable_id)

/-- Integrability and domination facts used to differentiate under the posterior, on a
neighbourhood of `t`. -/
private theorem hasDerivAt_log_sideZ (hw : ∀ k, Measurable (w k)) (hv : ∀ j, Measurable (v j))
    (hB : 0 ≤ B) (hwb : ∀ k x, |w k x| ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {t : ℝ} (ht : 0 < t)
    (p : α × (K ⊕ ι → ℝ)) :
    HasDerivAt (fun r => Real.log (∫ x, Real.exp (sideEnergy b w v r p x) ∂ν))
        (∫ x, sideDrift v t p x ∂ρ[ν, b, w, v, t, p]) t ∧
      HasDerivAt (fun r => ∫ x, sideDrift v r p x ∂ρ[ν, b, w, v, r, p])
        ((∫ x, -(∑ j, p.2 (.inr j) * v j x) / (4 * t * √t) ∂ρ[ν, b, w, v, t, p]) +
          ((∫ x, sideDrift v t p x * sideDrift v t p x ∂ρ[ν, b, w, v, t, p]) -
            (∫ x, sideDrift v t p x ∂ρ[ν, b, w, v, t, p]) *
              ∫ x, sideDrift v t p x ∂ρ[ν, b, w, v, t, p])) t := by
  have h2 : (0 : ℝ) < t / 2 := by positivity
  set E : ℝ := ∑ k, ((((∑ k, |b k|) + √(2 * t)) * B + |p.2 k|) *
    (((∑ k, |b k|) + √(2 * t)) * B) + (((∑ k, |b k|) + √(2 * t)) * B) ^ 2 / 2)
  set D := driftBound B (t / 2) p
  set D' := (∑ j, |p.2 (.inr j)| * B) / (4 * (t / 2) * √(t / 2))
  have hs : Icc (t / 2) (2 * t) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hE (r : ℝ) (hr : r ∈ Icc (t / 2) (2 * t)) (x : α) :
      |sideEnergy b w v r p x| ≤ E := abs_sideEnergy_le hwb hvb hr.2 p x
  have hexp (r : ℝ) (hr : r ∈ Icc (t / 2) (2 * t)) (x : α) :
      Real.exp (sideEnergy b w v r p x) ≤ Real.exp E :=
    Real.exp_le_exp.2 ((le_abs_self _).trans (hE r hr x))
  have hD (r : ℝ) (hr : r ∈ Icc (t / 2) (2 * t)) (x : α) : |sideDrift v r p x| ≤ D :=
    (abs_sideDrift_le hB hvb r p x).trans (driftBound_le_of_le hB h2 hr.1 p)
  have hD' (r : ℝ) (hr : r ∈ Icc (t / 2) (2 * t)) (x : α) :
      |-(∑ j, p.2 (.inr j) * v j x) / (4 * r * √r)| ≤ D' :=
    abs_drift_deriv_le hB hvb h2 hr.1 p x
  have hm (r : ℝ) : AEStronglyMeasurable (fun x => Real.exp (sideEnergy b w v r p x)) ν :=
    (measurable_sideEnergy hw hv r p).exp.aestronglyMeasurable
  have hi : Integrable (fun x => Real.exp (sideEnergy b w v t p x)) ν :=
    integrable_of_measurable_bound (measurable_sideEnergy hw hv t p).exp fun x => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact hexp t ⟨by linarith, by linarith⟩ x
  have hdm : AEStronglyMeasurable
      (fun x => sideDrift v t p x * Real.exp (sideEnergy b w v t p x)) ν :=
    ((measurable_sideDrift hv t p).mul
      (measurable_sideEnergy hw hv t p).exp).aestronglyMeasurable
  have hdb : ∀ᵐ x ∂ν, ∀ r ∈ Icc (t / 2) (2 * t),
      |sideDrift v r p x * Real.exp (sideEnergy b w v r p x)| ≤ D * Real.exp E :=
    ae_of_all _ fun x r hr => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hD r hr x) (hexp r hr x) (Real.exp_pos _).le
        ((abs_nonneg _).trans (hD r hr x))
  have hd : ∀ᵐ x ∂ν, ∀ r ∈ Icc (t / 2) (2 * t),
      HasDerivAt (fun q => sideEnergy b w v q p x) (sideDrift v r p x) r :=
    ae_of_all _ fun x r hr => hasDerivAt_sideEnergy (h2.trans_le hr.1) p x
  refine ⟨hasDerivAt_log_integral_exp_of_dominated hs (.of_forall hm) hi hdm
    (integrable_const _) hdb hd, ?_⟩
  refine hasDerivAt_integral_tilted_moving (e := fun r => sideEnergy b w v r p)
    (e' := fun r => sideDrift v r p) (F := fun r => sideDrift v r p)
    (F' := fun r x => -(∑ j, p.2 (.inr j) * v j x) / (4 * r * √r)) hs (.of_forall hm) hi hdm
    (integrable_const (D * Real.exp E)) hdb hd
    (.of_forall fun r => (measurable_sideDrift hv r p).aestronglyMeasurable) ?_ (C := D)
    (ae_of_all _ fun x r hr => hD r hr x) (integrable_const (D' * Real.exp E))
    (ae_of_all _ fun x r hr => mul_le_mul (hD' r hr x) (hexp r hr x) (Real.exp_pos _).le
      ((abs_nonneg _).trans (hD' r hr x)))
    (ae_of_all _ fun x r hr => hasDerivAt_sideDrift (h2.trans_le hr.1) p x)
  exact (((Finset.measurable_sum _ fun j _ => (hv j).const_mul _).neg).div_const
    _).aestronglyMeasurable

/-! ### The convex function and its mean -/

/-- `∑_j |z'_j|`, the size of the noise of the side channel. -/
private def sideNoise (p : α × (K ⊕ ι → ℝ)) : ℝ := ∑ j : ι, |p.2 (.inr j)|

/-- The posterior mean of the drift: the derivative in `t` of the log-partition function. -/
private def sideMean (ν : Measure α) (b : K → ℝ) (w : K → α → ℝ) (v : ι → α → ℝ) (t : ℝ)
    (p : α × (K ⊕ ι → ℝ)) : ℝ :=
  ∫ x, sideDrift v t p x ∂ρ[ν, b, w, v, t, p]

/-- The posterior variance of the drift. -/
private def sideVar (ν : Measure α) (b : K → ℝ) (w : K → α → ℝ) (v : ι → α → ℝ) (t : ℝ)
    (p : α × (K ⊕ ι → ℝ)) : ℝ :=
  (∫ x, sideDrift v t p x * sideDrift v t p x ∂ρ[ν, b, w, v, t, p]) -
    sideMean ν b w v t p * sideMean ν b w v t p

/-- The log-partition function made convex in `t`. -/
private def convexLogZ (ν : Measure α) (b : K → ℝ) (w : K → α → ℝ) (v : ι → α → ℝ) (B t : ℝ)
    (p : α × (K ⊕ ι → ℝ)) : ℝ :=
  Real.log (∫ x, Real.exp (sideEnergy b w v t p x) ∂ν) - B * √t * sideNoise p

/-- The derivative in `t` of `convexLogZ`. -/
private def convexLogZDeriv (ν : Measure α) (b : K → ℝ) (w : K → α → ℝ) (v : ι → α → ℝ)
    (B t : ℝ) (p : α × (K ⊕ ι → ℝ)) : ℝ :=
  sideMean ν b w v t p - B * sideNoise p / (2 * √t)

private theorem isProbabilityMeasure_sideTilt (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (t : ℝ) (p : α × (K ⊕ ι → ℝ)) :
    IsProbabilityMeasure ρ[ν, b, w, v, t, p] := by
  rw [← separablePosterior_eq]
  refine isProbabilityMeasure_separablePosterior (fun k => ?_) _ _ _
  rcases k with k | j
  exacts [hw k, hv j]

private theorem abs_integral_sideTilt_le (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (t : ℝ) (p : α × (K ⊕ ι → ℝ)) {f : α → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) : |∫ x, f x ∂ρ[ν, b, w, v, t, p]| ≤ M := by
  have := isProbabilityMeasure_sideTilt (ν := ν) (b := b) hw hv t p
  have h := norm_integral_le_of_norm_le_const (μ := ρ[ν, b, w, v, t, p]) (f := f) (C := M)
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf x)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

private theorem sideVar_nonneg_and_le (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) (t : ℝ)
    (p : α × (K ⊕ ι → ℝ)) :
    0 ≤ sideVar ν b w v t p ∧ sideVar ν b w v t p ≤ driftBound B t p ^ 2 := by
  have := isProbabilityMeasure_sideTilt (ν := ν) (b := b) hw hv t p
  have hD := abs_sideDrift_le hB hvb t p
  have hL : MemLp (sideDrift v t p) 2 ρ[ν, b, w, v, t, p] :=
    MemLp.of_bound (measurable_sideDrift hv t p).aestronglyMeasurable (driftBound B t p)
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hD x)
  have h := variance_eq_sub hL
  simp only [Pi.pow_apply, sq] at h
  refine ⟨h.le.trans' (variance_nonneg _ _), ?_⟩
  refine (sub_le_self _ (mul_self_nonneg _)).trans ((le_abs_self _).trans ?_)
  refine abs_integral_sideTilt_le hw hv t p fun x => ?_
  rw [abs_mul, sq]
  exact mul_le_mul (hD x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hD x))

private theorem hasDerivAt_convexLogZ (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hwb : ∀ k x, |w k x| ≤ B)
    (hvb : ∀ j x, |v j x| ≤ B) {t : ℝ} (ht : 0 < t) (p : α × (K ⊕ ι → ℝ)) :
    HasDerivAt (fun r => convexLogZ ν b w v B r p) (convexLogZDeriv ν b w v B t p) t := by
  have h := (hasDerivAt_log_sideZ (ν := ν) (b := b) hw hv hB hwb hvb ht p).1
  refine (h.sub (((Real.hasDerivAt_sqrt ht.ne').const_mul B).mul_const (sideNoise p))).congr_deriv
    ?_
  rw [convexLogZDeriv, sideMean]
  ring

/-- The second derivative of `convexLogZ` dominates the posterior variance of the drift. -/
private theorem exists_hasDerivAt_convexLogZDeriv (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hwb : ∀ k x, |w k x| ≤ B)
    (hvb : ∀ j x, |v j x| ≤ B) {t : ℝ} (ht : 0 < t) (p : α × (K ⊕ ι → ℝ)) :
    ∃ g'', HasDerivAt (fun r => convexLogZDeriv ν b w v B r p) g'' t ∧
      sideVar ν b w v t p ≤ g'' := by
  have h := (hasDerivAt_log_sideZ (ν := ν) (b := b) hw hv hB hwb hvb ht p).2
  have hs : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hn : HasDerivAt (fun r => B * sideNoise p / (2 * √r))
      (-(B * sideNoise p / (4 * t * √t))) t := by
    refine ((hasDerivAt_const t (B * sideNoise p)).div
      ((Real.hasDerivAt_sqrt ht.ne').const_mul 2) (mul_ne_zero two_ne_zero hs)).congr_deriv ?_
    have e := Real.mul_self_sqrt ht.le
    field_simp
    linear_combination (4 * B * sideNoise p) * e
  refine ⟨_, h.sub hn, ?_⟩
  have hd : |∫ x, -(∑ j, p.2 (.inr j) * v j x) / (4 * t * √t) ∂ρ[ν, b, w, v, t, p]| ≤
      B * sideNoise p / (4 * t * √t) := by
    refine abs_integral_sideTilt_le hw hv t p fun x => ?_
    rw [abs_div, abs_neg, abs_of_pos (show 0 < 4 * t * √t by positivity), sideNoise,
      Finset.mul_sum]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hvb _ _) (abs_nonneg _)
  have h' := (abs_le.1 hd).1
  rw [sideVar, sideMean]
  linarith only [h']

private theorem convexOn_convexLogZ (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hwb : ∀ k x, |w k x| ≤ B)
    (hvb : ∀ j x, |v j x| ≤ B) (p : α × (K ⊕ ι → ℝ)) :
    ConvexOn ℝ (Ioi 0) fun t => convexLogZ ν b w v B t p := by
  have h1 (t : ℝ) (ht : 0 < t) := hasDerivAt_convexLogZ (ν := ν) (b := b) hw hv hB hwb hvb ht p
  choose g'' h2 h3 using fun (t : ℝ) (ht : 0 < t) =>
    exists_hasDerivAt_convexLogZDeriv (ν := ν) (b := b) hw hv hB hwb hvb ht p
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => convexLogZDeriv ν b w v B t p)
    (f'' := fun t => if ht : 0 < t then g'' t ht else 0) (convex_Ioi 0)
    (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
  all_goals simp only [interior_Ioi] at ht ⊢
  · exact (h1 t ht).hasDerivWithinAt
  · have h0 : 0 < t := ht
    simp only [dite_eq_left h0]
    exact (h2 t h0).hasDerivWithinAt
  · have h0 : 0 < t := ht
    simp only [dite_eq_left h0]
    exact (sideVar_nonneg_and_le hw hv hB hvb t p).1.trans (h3 t h0)

/-! ### Integrability in the signal and the noise -/

omit [IsProbabilityMeasure ν] in
private theorem measurable_sideMean_joint (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) :
    Measurable fun q : ℝ × (α × (K ⊕ ι → ℝ)) => sideMean ν b w v q.1 q.2 :=
  measurable_integral_tilted_dep (measurable_sideEnergy_joint hw hv)
    (measurable_sideDrift_joint hv)

omit [IsProbabilityMeasure ν] in
private theorem measurable_sideVar_joint (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) :
    Measurable fun q : ℝ × (α × (K ⊕ ι → ℝ)) => sideVar ν b w v q.1 q.2 :=
  (measurable_integral_tilted_dep (measurable_sideEnergy_joint hw hv)
    ((measurable_sideDrift_joint hv).mul (measurable_sideDrift_joint hv))).sub
    ((measurable_sideMean_joint hw hv).mul (measurable_sideMean_joint hw hv))

omit [IsProbabilityMeasure ν] in
private theorem measurable_sideMean (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (t : ℝ) : Measurable (sideMean ν b w v t) := by
  have h : Measurable fun q : (α × (K ⊕ ι → ℝ)) × α => ((t, q.1), q.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact measurable_integral_tilted_dep (μ := ν) (e := sideEnergy b w v t) (Y := sideDrift v t)
    ((measurable_sideEnergy_joint hw hv).comp h) ((measurable_sideDrift_joint hv).comp h)

private theorem memLp_sideNoise :
    MemLp (sideNoise (α := α) (K := K) (ι := ι)) 2
      (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)) :=
  memLp_finsetSum _ fun j _ => memLp_noise (.inr j)

private theorem memLp_sideMean (hw : ∀ k, Measurable (w k)) (hv : ∀ j, Measurable (v j))
    (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) (t : ℝ) :
    MemLp (sideMean ν b w v t) 2 (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)) := by
  refine (memLp_driftBound (ν := ν) B t).of_le (measurable_sideMean hw hv t).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (abs_integral_sideTilt_le hw hv t p (abs_sideDrift_le hB hvb t p)).trans (le_abs_self _)

private theorem memLp_convexLogZDeriv (hw : ∀ k, Measurable (w k)) (hv : ∀ j, Measurable (v j))
    (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) (t : ℝ) :
    MemLp (convexLogZDeriv ν b w v B t) 2
      (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)) := by
  refine ((memLp_sideMean (ν := ν) (b := b) hw hv hB hvb t).sub
    ((memLp_sideNoise (ν := ν)).const_mul (B / (2 * √t)))).ae_eq (ae_of_all _ fun p => ?_)
  rw [Pi.sub_apply, convexLogZDeriv]
  ring

private theorem measurable_sideLogZ (hw : ∀ k, Measurable (w k)) (hv : ∀ j, Measurable (v j))
    (t : ℝ) : Measurable fun p : α × (K ⊕ ι → ℝ) =>
      Real.log (∫ x, Real.exp (sideEnergy b w v t p x) ∂ν) := by
  simp_rw [← separableLogZ_eq]
  refine measurable_separableLogZ (fun k => ?_) _
  rcases k with k | j
  exacts [hw k, hv j]

private theorem memLp_sideLogZ (hw : ∀ k, Measurable (w k)) (hv : ∀ j, Measurable (v j))
    (hwb : ∀ k x, |w k x| ≤ B) (hvb : ∀ j x, |v j x| ≤ B) (t : ℝ) :
    MemLp (fun p : α × (K ⊕ ι → ℝ) => Real.log (∫ x, Real.exp (sideEnergy b w v t p x) ∂ν)) 2
      (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)) := by
  simp_rw [← separableLogZ_eq]
  refine memLp_separableLogZ ν (fun k => ?_) (B := B) (fun k x => ?_) _
  · rcases k with k | j
    exacts [hw k, hv j]
  · rcases k with k | j
    exacts [hwb k x, hvb j x]

private theorem memLp_convexLogZ (hw : ∀ k, Measurable (w k)) (hv : ∀ j, Measurable (v j))
    (hwb : ∀ k x, |w k x| ≤ B) (hvb : ∀ j x, |v j x| ≤ B) (t : ℝ) :
    MemLp (convexLogZ ν b w v B t) 2 (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)) :=
  (memLp_sideLogZ (ν := ν) (b := b) hw hv hwb hvb t).sub
    ((memLp_sideNoise (ν := ν)).const_mul (B * √t))

/-! ### The size of the side noise -/

omit [MeasurableSpace α] [Fintype K] in
private theorem sideNoise_eq (p : α × (K ⊕ ι → ℝ)) :
    sideNoise p = ∑ k ∈ Finset.univ.map (Function.Embedding.inr (α := K) (β := ι)), |p.2 k| := by
  rw [Finset.sum_map, sideNoise]
  rfl

private theorem integral_sideNoise_le :
    ∫ p, sideNoise p ∂(ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)) ≤
      Fintype.card ι := by
  simp_rw [sideNoise_eq]
  rw [integral_fun_snd (fun z : K ⊕ ι → ℝ =>
    ∑ k ∈ Finset.univ.map Function.Embedding.inr, |z k|), probReal_univ, one_smul]
  refine (integral_sum_abs_eval_pi_gaussianReal_le _).trans_eq ?_
  rw [Finset.card_map, Finset.card_univ]

private theorem variance_sideNoise_le :
    Var[sideNoise (α := α) (K := K) (ι := ι);
      ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)] ≤ Fintype.card ι := by
  have hm : AEMeasurable (fun z : K ⊕ ι → ℝ =>
      ∑ k ∈ Finset.univ.map Function.Embedding.inr, |z k|)
      (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1) :=
    (Finset.measurable_sum _ fun k _ =>
      continuous_abs.measurable.comp (measurable_pi_apply k)).aemeasurable
  rw [funext sideNoise_eq, (measurePreserving_snd (μ := ν)).variance_fun_comp hm]
  refine (variance_sum_abs_eval_pi_gaussianReal_le _).trans_eq ?_
  rw [Finset.card_map, Finset.card_univ]

/-! ### The estimates averaged over the signal-to-noise ratio -/

private theorem intervalIntegrable_integral_sideVar (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun t => ∫ p, sideVar ν b w v t p
      ∂(ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) volume s (2 * s) := by
  set P := ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1) with hP
  refine intervalIntegrable_of_measurable_of_abs_le
    (measurable_sideVar_joint hw hv).stronglyMeasurable.integral_prod_right'.measurable
    (by linarith : s ≤ 2 * s)
    (M := ∫ p, driftBound B s p ^ 2 ∂P) fun t ht => ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (memLp_driftBound (ν := ν) B s).integrable_sq
    (ae_of_all _ fun p => ?_)
  have h := sideVar_nonneg_and_le (ν := ν) (b := b) hw hv hB hvb t p
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  have h0 : 0 ≤ driftBound B t p := Finset.sum_nonneg fun j _ => by positivity
  exact h.2.trans (pow_le_pow_left₀ h0 (driftBound_le_of_le hB hs ht.1.le p) 2)

private theorem intervalIntegrable_integral_sq_sub (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {s : ℝ} (hs : 0 < s) :
    let P := ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)
    IntervalIntegrable (fun t => ∫ p, (convexLogZDeriv ν b w v B t p -
      ∫ q, convexLogZDeriv ν b w v B t q ∂P) ^ 2 ∂P) volume s (2 * s) := by
  intro P
  have hg : Measurable fun q : ℝ × (α × (K ⊕ ι → ℝ)) => convexLogZDeriv ν b w v B q.1 q.2 := by
    have hZ : Measurable (sideNoise (α := α) (K := K) (ι := ι)) :=
      Finset.measurable_sum _ fun j _ =>
        continuous_abs.measurable.comp ((measurable_pi_apply _).comp measurable_snd)
    exact (measurable_sideMean_joint hw hv).sub (((hZ.comp measurable_snd).const_mul B).div
      (measurable_fst.sqrt.const_mul 2))
  have hG : Measurable fun t => ∫ q, convexLogZDeriv ν b w v B t q ∂P :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  set Z := fun p : α × (K ⊕ ι → ℝ) => driftBound B s p + B / (2 * √s) * sideNoise p with hZ
  have hZ2 : MemLp Z 2 P :=
    (memLp_driftBound (ν := ν) B s).add ((memLp_sideNoise (ν := ν)).const_mul _)
  refine intervalIntegrable_of_measurable_of_abs_le ((hg.sub (hG.comp measurable_fst)).pow_const
    2).stronglyMeasurable.integral_prod_right'.measurable
    (by linarith : s ≤ 2 * s) (M := ∫ p, Z p ^ 2 ∂P)
    fun t ht => ?_
  have hgt := memLp_convexLogZDeriv (ν := ν) (b := b) (B := B) hw hv hB hvb t
  simp only [Pi.sub_apply, Function.comp_apply]
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
    ← variance_eq_integral hgt.aestronglyMeasurable.aemeasurable]
  refine (variance_le_expectation_sq hgt.aestronglyMeasurable).trans
    (integral_mono hgt.integrable_sq hZ2.integrable_sq fun p => ?_)
  have h1 : |sideMean ν b w v t p| ≤ driftBound B s p :=
    (abs_integral_sideTilt_le hw hv t p (abs_sideDrift_le hB hvb t p)).trans
      (driftBound_le_of_le hB hs ht.1.le p)
  have hn : 0 ≤ sideNoise p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : |B * sideNoise p / (2 * √t)| ≤ B / (2 * √s) * sideNoise p := by
    have hsr := Real.sqrt_pos.2 hs
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hB hn) (by positivity)), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hB hn) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.1.le) zero_le_two)
  refine sq_le_sq' ?_ ?_
  all_goals
    have h := (abs_le.1 ((abs_sub _ _).trans (add_le_add h1 h2) :
      |convexLogZDeriv ν b w v B t p| ≤ Z p))
  exacts [h.1, h.2]

/-- **Thermal fluctuations.** The posterior variance of the drift, averaged over `[s, 2 s]` and over
the signal and the noise, is at most the increment of the derivative of the mean. -/
private theorem intervalIntegral_integral_sideVar_le (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hwb : ∀ k x, |w k x| ≤ B)
    (hvb : ∀ j x, |v j x| ≤ B) {s : ℝ} (hs : 0 < s) :
    ∫ t in s..2 * s, (∫ p, sideVar ν b w v t p
        ∂(ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) ≤
      (∫ p, convexLogZDeriv ν b w v B (2 * s) p
        ∂(ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) -
      ∫ p, convexLogZDeriv ν b w v B s p
        ∂(ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)) := by
  set P := ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1) with hP
  have h12 : s ≤ 2 * s := by linarith
  have hint : Integrable (Function.uncurry fun t p => sideVar ν b w v t p)
      ((volume.restrict (Ioc s (2 * s))).prod P) := by
    refine ((memLp_driftBound (ν := ν) B s).integrable_sq.comp_snd _).mono'
      (measurable_sideVar_joint hw hv).aestronglyMeasurable ?_
    have h : ∀ᵐ q ∂(volume.restrict (Ioc s (2 * s))).prod P, q.1 ∈ Ioc s (2 * s) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h] with q hq
    have h' := sideVar_nonneg_and_le (ν := ν) (b := b) hw hv hB hvb q.1 q.2
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg h'.1]
    have h0 : 0 ≤ driftBound B q.1 q.2 := Finset.sum_nonneg fun j _ => by positivity
    exact h'.2.trans (pow_le_pow_left₀ h0 (driftBound_le_of_le hB hs hq.1.le q.2) 2)
  have hg' (t : ℝ) : Integrable (convexLogZDeriv ν b w v B t) P :=
    (memLp_convexLogZDeriv (ν := ν) (b := b) hw hv hB hvb t).integrable one_le_two
  rw [intervalIntegral.integral_of_le h12, integral_integral_swap hint, ← integral_sub (hg' _)
    (hg' _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => integral_nonneg fun t =>
    (sideVar_nonneg_and_le hw hv hB hvb t p).1) ((hg' _).sub (hg' _)) ?_
  filter_upwards [hint.prod_left_ae] with p hp
  have hpos {t : ℝ} (ht : t ∈ Icc s (2 * s)) : 0 < t := hs.trans_le ht.1
  choose g'' h1 h2 using fun (t : ℝ) (ht : 0 < t) =>
    exists_hasDerivAt_convexLogZDeriv (ν := ν) (b := b) hw hv hB hwb hvb ht p
  rw [← intervalIntegral.integral_of_le h12]
  refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g := fun t => convexLogZDeriv ν b w v B t p)
    (g' := fun t => if ht : 0 < t then g'' t ht else 0) h12
    (fun t ht => (h1 t (hpos ht)).continuousAt.continuousWithinAt) (fun t ht => ?_)
    ((integrableOn_Icc_iff_integrableOn_Ioc).2 hp) fun t ht => ?_
  · have h0 := hpos (Ioo_subset_Icc_self ht)
    simp only [dite_eq_left h0]
    exact (h1 t h0).hasDerivWithinAt
  · have h0 := hpos (Ioo_subset_Icc_self ht)
    simp only [dite_eq_left h0]
    exact h2 t h0

private theorem variance_convexLogZ_le (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hwb : ∀ k x, |w k x| ≤ B) (hvb : ∀ j x, |v j x| ≤ B)
    {t T V : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hV : Var[fun p => Real.log (∫ x, Real.exp (sideEnergy b w v t p x) ∂ν);
      ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)] ≤ V) :
    Var[convexLogZ ν b w v B t; ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)] ≤
      2 * V + 2 * (B ^ 2 * T * Fintype.card ι) := by
  refine (variance_fun_sub_le_two_mul (memLp_sideLogZ (ν := ν) (b := b) hw hv hwb hvb t)
    ((memLp_sideNoise (ν := ν)).const_mul (B * √t))).trans ?_
  rw [variance_const_mul, mul_pow, Real.sq_sqrt ht]
  have h := variance_sideNoise_le (α := α) (K := K) (ι := ι) (ν := ν)
  have hT : 0 ≤ T := ht.trans htT
  gcongr

/-- The derivative of the mean of `convexLogZ` is `O(card ι)`. -/
private theorem abs_integral_convexLogZDeriv_le (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {r t : ℝ} (hr : 0 < r)
    (hrt : r ≤ t) :
    |∫ p, convexLogZDeriv ν b w v B t p
        ∂(ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))| ≤
      Fintype.card ι * (3 * B ^ 2 / 2 + B / √r) := by
  set P := ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1) with hP
  have hsr := Real.sqrt_pos.2 hr
  have hst : √r ≤ √t := Real.sqrt_le_sqrt hrt
  have hZ0 (p : α × (K ⊕ ι → ℝ)) : 0 ≤ sideNoise p :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hZi : Integrable (sideNoise (α := α) (K := K) (ι := ι)) P :=
    (memLp_sideNoise (ν := ν)).integrable one_le_two
  have hpt (p : α × (K ⊕ ι → ℝ)) : ‖convexLogZDeriv ν b w v B t p‖ ≤
      Fintype.card ι * (3 * B ^ 2 / 2) + B / √r * sideNoise p := by
    have h1 := abs_integral_sideTilt_le (ν := ν) (b := b) (w := w) hw hv t p
      (abs_sideDrift_le hB hvb t p)
    have h2 : driftBound B t p =
        Fintype.card ι * (3 * B ^ 2 / 2) + B / (2 * √t) * sideNoise p := by
      rw [driftBound, sideNoise, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    have h3 : |B * sideNoise p / (2 * √t)| = B / (2 * √t) * sideNoise p := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hB (hZ0 p)) (by positivity)), div_mul_eq_mul_div]
    have h4 : B / (2 * √t) * sideNoise p + B / (2 * √t) * sideNoise p ≤
        B / √r * sideNoise p := by
      have e : B / (2 * √t) * sideNoise p + B / (2 * √t) * sideNoise p =
          B / √t * sideNoise p := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hB hsr hst) (hZ0 p)
    rw [Real.norm_eq_abs, convexLogZDeriv]
    refine (abs_sub _ _).trans ?_
    rw [h3]
    change |sideMean ν b w v t p| ≤ _ at h1
    rw [h2] at h1
    linarith only [h1, h4]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const _).add (hZi.const_mul _))
    (ae_of_all _ hpt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hZi.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, mul_add]
  refine add_le_add le_rfl ?_
  rw [mul_comm (Fintype.card ι : ℝ)]
  exact mul_le_mul_of_nonneg_left integral_sideNoise_le (div_nonneg hB hsr.le)

/-- The fluctuations of the posterior mean of the drift are those of the derivative of the convex
function, up to the fluctuations of the side noise. -/
private theorem integral_sq_sideMean_sub_le (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {t : ℝ} (ht : 0 < t) :
    let P := ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)
    ∫ p, (sideMean ν b w v t p - ∫ q, sideMean ν b w v t q ∂P) ^ 2 ∂P ≤
      2 * (∫ p, (convexLogZDeriv ν b w v B t p -
          ∫ q, convexLogZDeriv ν b w v B t q ∂P) ^ 2 ∂P) +
        B ^ 2 * Fintype.card ι / (2 * t) := by
  intro P
  have hg := memLp_convexLogZDeriv (ν := ν) (b := b) hw hv hB hvb t
  have hZ := (memLp_sideNoise (α := α) (K := K) (ι := ι) (ν := ν)).const_mul (-(B / (2 * √t)))
  have hm := memLp_sideMean (ν := ν) (b := b) hw hv hB hvb t
  have e : sideMean ν b w v t = fun p => convexLogZDeriv ν b w v B t p -
      -(B / (2 * √t)) * sideNoise p := by
    funext p
    rw [convexLogZDeriv]
    ring
  rw [← variance_eq_integral hm.aestronglyMeasurable.aemeasurable,
    ← variance_eq_integral hg.aestronglyMeasurable.aemeasurable, e]
  refine (variance_fun_sub_le_two_mul hg hZ).trans (add_le_add le_rfl ?_)
  rw [variance_const_mul, neg_sq, div_pow, mul_pow, Real.sq_sqrt ht.le]
  have h := variance_sideNoise_le (α := α) (K := K) (ι := ι) (ν := ν)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    zero_le_two).trans (le_of_eq ?_)
  field_simp

/-- The variance of the side-channel observable under the posterior, averaged over the signal and
the noise, splits into the thermal part and the fluctuations of the posterior mean. -/
private theorem quenchedPosterior_sq_sideDerivative_sub_le (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {t : ℝ} (ht : 0 < t) :
    let P := ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)
    let J : Finset (K ⊕ ι) := Finset.univ.map Function.Embedding.inr
    let a : K ⊕ ι → ℝ := Sum.elim b fun _ => √t
    let L := fun (p : α × (K ⊕ ι → ℝ)) x => sideDerivative J a (Sum.elim w v) p.1 p.2 x
    quenchedPosterior ν a (Sum.elim w v)
        (fun p x => (L p x - quenchedPosterior ν a (Sum.elim w v) L) ^ 2) ≤
      (∫ p, sideVar ν b w v t p ∂P) +
        2 * (∫ p, (convexLogZDeriv ν b w v B t p -
          ∫ q, convexLogZDeriv ν b w v B t q ∂P) ^ 2 ∂P) +
        B ^ 2 * Fintype.card ι / (2 * t) := by
  intro P J a L
  have hL (p : α × (K ⊕ ι → ℝ)) (x : α) : L p x = -sideDrift v t p x :=
    sideDerivative_eq_neg_sideDrift p x
  have hmL : MemLp (sideMean ν b w v t) 2 P := memLp_sideMean hw hv hB hvb t
  have hc : quenchedPosterior ν a (Sum.elim w v) L = -∫ p, sideMean ν b w v t p ∂P := by
    rw [quenchedPosterior_def, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hL, a, separablePosterior_eq, sideMean, integral_neg]
  set c := ∫ p, sideMean ν b w v t p ∂P with hcdef
  have hinner (p : α × (K ⊕ ι → ℝ)) :
      ∫ x, (L p x - quenchedPosterior ν a (Sum.elim w v) L) ^ 2
          ∂separablePosterior ν a (Sum.elim w v) p.1 p.2 =
        sideVar ν b w v t p + (sideMean ν b w v t p - c) ^ 2 := by
    have := isProbabilityMeasure_sideTilt (ν := ν) (b := b) (w := w) hw hv t p
    have hb (x : α) : ‖sideDrift v t p x‖ ≤ driftBound B t p := by
      rw [Real.norm_eq_abs]; exact abs_sideDrift_le hB hvb t p x
    have h1 : Integrable (sideDrift v t p) ρ[ν, b, w, v, t, p] :=
      .of_bound (measurable_sideDrift hv t p).aestronglyMeasurable _ (.of_forall hb)
    have h2 : Integrable (fun x => sideDrift v t p x * sideDrift v t p x) ρ[ν, b, w, v, t, p] :=
      h1.mul_bdd (measurable_sideDrift hv t p).aestronglyMeasurable (.of_forall hb)
    have e : (fun x => (L p x - quenchedPosterior ν a (Sum.elim w v) L) ^ 2) = fun x =>
        sideDrift v t p x * sideDrift v t p x - 2 * c * sideDrift v t p x + c ^ 2 := by
      funext x
      rw [hL, hc]
      ring
    have e2 : separablePosterior ν a (Sum.elim w v) p.1 p.2 = ρ[ν, b, w, v, t, p] :=
      separablePosterior_eq t p
    have i1 : Integrable (fun x => sideDrift v t p x * sideDrift v t p x -
        2 * c * sideDrift v t p x) ρ[ν, b, w, v, t, p] := h2.sub (h1.const_mul _)
    rw [e, e2, integral_add i1 (integrable_const _), integral_sub h2 (h1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, sideVar, sideMean]
    ring
  have hT : Integrable (sideVar ν b w v t) P := by
    refine (memLp_driftBound (ν := ν) B t).integrable_sq.mono'
      ((measurable_sideVar_joint hw hv).comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    have h := sideVar_nonneg_and_le (ν := ν) (b := b) (w := w) hw hv hB hvb t p
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hsq : Integrable (fun p => (sideMean ν b w v t p - c) ^ 2) P :=
    (hmL.sub (memLp_const c)).integrable_sq
  rw [quenchedPosterior_def, integral_congr_ae (ae_of_all _ hinner), integral_add hT hsq,
    add_assoc]
  refine add_le_add le_rfl ?_
  exact integral_sq_sideMean_sub_le hw hv hB hvb ht

/-- At each signal-to-noise ratio `t ≥ s`, the fluctuations of the overlap are bounded by the
thermal fluctuations and those of the derivative of the convex function. -/
private theorem quenchedPosterior_sq_sideOverlap_le [StandardBorelSpace α] [Nonempty α]
    (hw : ∀ k, Measurable (w k)) (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B)
    (hwb : ∀ k x, |w k x| ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    let P := ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)
    let J : Finset (K ⊕ ι) := Finset.univ.map Function.Embedding.inr
    let Q := fun (p : α × (K ⊕ ι → ℝ)) x => sideOverlap J (Sum.elim w v) p.1 x
    quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v)
        (fun p x => (Q p x - quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v) Q) ^ 2) ≤
      4 * ((∫ p, sideVar ν b w v t p ∂P) +
        2 * (∫ p, (convexLogZDeriv ν b w v B t p -
          ∫ q, convexLogZDeriv ν b w v B t q ∂P) ^ 2 ∂P) +
        B ^ 2 * Fintype.card ι / (2 * s)) := by
  intro P J Q
  have ht0 : 0 < t := hs.trans_le hst
  have hu : ∀ k, Measurable (Sum.elim w v k) := by
    rintro (k | j)
    exacts [hw k, hv j]
  have hub : ∀ (k : K ⊕ ι) x, |Sum.elim w v k x| ≤ B := by
    rintro (k | j) x
    exacts [hwb k x, hvb j x]
  have hJ : ∀ k ∈ J, Sum.elim b (fun _ => √t) k ≠ (0 : ℝ) := by
    intro k hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hk
    exact (Real.sqrt_pos.2 ht0).ne'
  refine (quenchedPosterior_sq_sideOverlap_sub_le (ν := ν) hu hB hub J hJ).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (quenchedPosterior_sq_sideDerivative_sub_le hw hv hB hvb ht0).trans
    (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hst zero_le_two)

/-- Assembly of the thermal and disorder estimates. -/
private theorem intervalIntegral_le_of_split [StandardBorelSpace α] [Nonempty α]
    (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hwb : ∀ k x, |w k x| ≤ B)
    (hvb : ∀ j x, |v j x| ≤ B) {s δ M X Vg : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hM0 : 0 ≤ M) (hMX : M ≤ X)
    (hT : ∫ t in s..2 * s, (∫ p, sideVar ν b w v t p
        ∂(ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) ≤ M)
    (hW : ∫ t in s..2 * s, (∫ p, (convexLogZDeriv ν b w v B t p -
          ∫ q, convexLogZDeriv ν b w v B t q
            ∂(ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) ^ 2
        ∂(ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) ≤
      4 * δ * M ^ 2 + 18 * Vg * s / δ ^ 2) :
    let J : Finset (K ⊕ ι) := Finset.univ.map Function.Embedding.inr
    let Q := fun (p : α × (K ⊕ ι → ℝ)) x => sideOverlap J (Sum.elim w v) p.1 x
    ∫ t in s..2 * s, quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v)
        (fun p x => (Q p x - quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v) Q) ^ 2) ≤
      4 * (X + 8 * δ * X ^ 2 + 36 * Vg * s / δ ^ 2 + B ^ 2 * Fintype.card ι / 2) := by
  intro J Q
  set P := ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1) with hP
  set T : ℝ → ℝ := fun t => ∫ p, sideVar ν b w v t p ∂P with hTdef
  set W : ℝ → ℝ := fun t => ∫ p, (convexLogZDeriv ν b w v B t p -
    ∫ q, convexLogZDeriv ν b w v B t q ∂P) ^ 2 ∂P with hWdef
  set c := B ^ 2 * Fintype.card ι / (2 * s) with hc
  have h12 : s ≤ 2 * s := by linarith
  have hTi : IntervalIntegrable T volume s (2 * s) :=
    intervalIntegrable_integral_sideVar hw hv hB hvb hs
  have hWi : IntervalIntegrable W volume s (2 * s) :=
    intervalIntegrable_integral_sq_sub hw hv hB hvb hs
  have hi : IntervalIntegrable (fun t => 4 * (T t + 2 * W t + c)) volume s (2 * s) :=
    ((hTi.add (hWi.const_mul 2)).add intervalIntegrable_const).const_mul 4
  have hpt (t : ℝ) (ht : t ∈ Ioc s (2 * s)) :=
    quenchedPosterior_sq_sideOverlap_le (ν := ν) (b := b) hw hv hB hwb hvb hs ht.1.le
  rw [intervalIntegral.integral_of_le h12]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc s (2 * s))] fun t =>
      quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v) (fun p x => (Q p x -
        quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v) Q) ^ 2) :=
    ae_of_all _ fun t => by
      dsimp only [Pi.zero_apply]
      rw [quenchedPosterior_def]
      exact integral_nonneg fun p => integral_nonneg fun x => sq_nonneg _
  refine (integral_mono_of_nonneg hnn ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).1 hi)
    ((ae_restrict_mem measurableSet_Ioc).mono hpt)).trans ?_
  rw [← intervalIntegral.integral_of_le h12, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hTi.add (hWi.const_mul 2)) intervalIntegrable_const,
    intervalIntegral.integral_add hTi (hWi.const_mul 2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  have e : (2 * s - s) * c = B ^ 2 * Fintype.card ι / 2 := by
    rw [hc]; field_simp; ring
  have hsqM : M ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hM0 hMX 2
  have h8 := mul_le_mul_of_nonneg_left hsqM (show 0 ≤ 8 * δ by positivity)
  have e2 : 36 * Vg * s / δ ^ 2 = 2 * (18 * Vg * s / δ ^ 2) := by ring
  change (∫ t in s..2 * s, T t) ≤ M at hT
  change (∫ t in s..2 * s, W t) ≤ _ at hW
  rw [e]
  linarith only [hT, hW, hMX, h8, e2]

/-- **Overlap concentration from a Gaussian side channel.** If the log-partition function of the
perturbed channel has variance at most `V` for `t ∈ [s - δ, 2 s + δ]`, then the variance of the
overlap `∑_j v_j(ξ) v_j(x)`, averaged over `t ∈ [s, 2 s]`, is at most
`4 (N C + 8 δ (N C)² + 36 (2 V + 5 B² s N) s / δ² + B² N / 2)`, where `N = card ι` and
`C = 3 B² + 2 B / √(s / 2)`. With `V = O(N)` and `δ = N^{-1/3}` this is `o(N²)`. -/
theorem intervalIntegral_quenchedPosterior_sq_sideOverlap_sub_le [StandardBorelSpace α]
    [Nonempty α] (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hwb : ∀ k x, |w k x| ≤ B)
    (hvb : ∀ j x, |v j x| ≤ B) {s δ V : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s / 2)
    (hV : ∀ t ∈ Icc (s - δ) (2 * s + δ),
      Var[fun p => separableLogZ ν (Sum.elim b fun _ => √t) (Sum.elim w v) p.1 p.2;
        ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)] ≤ V) :
    let J : Finset (K ⊕ ι) := Finset.univ.map Function.Embedding.inr
    let Q := fun (p : α × (K ⊕ ι → ℝ)) x => sideOverlap J (Sum.elim w v) p.1 x
    let C := 3 * B ^ 2 + 2 * B / √(s / 2)
    let N : ℝ := Fintype.card ι
    ∫ t in s..2 * s, quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v)
        (fun p x => (Q p x - quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v) Q) ^ 2) ≤
      4 * (N * C + 8 * δ * (N * C) ^ 2 + 36 * (2 * V + 5 * B ^ 2 * s * N) * s / δ ^ 2 +
        B ^ 2 * N / 2) := by
  intro J Q C N
  set P := ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1) with hP
  set G' : ℝ → ℝ := fun t => ∫ p, convexLogZDeriv ν b w v B t p ∂P with hG'
  set T : ℝ → ℝ := fun t => ∫ p, sideVar ν b w v t p ∂P with hTdef
  set W : ℝ → ℝ := fun t => ∫ p, (convexLogZDeriv ν b w v B t p - G' t) ^ 2 ∂P with hWdef
  set Vg := 2 * V + 5 * B ^ 2 * s * N with hVg
  have h12 : s ≤ 2 * s := by linarith
  have hδs' : δ < s := by linarith
  have hVt (t : ℝ) (ht : t ∈ Icc (s - δ) (2 * s + δ)) :
      Var[convexLogZ ν b w v B t; P] ≤ Vg := by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have h := hV t ht
    simp only [separableLogZ_eq] at h
    refine (variance_convexLogZ_le hw hv hwb hvb ht0 (T := 5 * s / 2)
      (by linarith [ht.2]) h).trans (le_of_eq ?_)
    simp only [hVg, N]
    ring
  have hWint := intervalIntegral_integral_sq_deriv_sub_le (μ := P)
    (g := convexLogZ ν b w v B) (g' := convexLogZDeriv ν b w v B)
    (fun p => convexOn_convexLogZ hw hv hB hwb hvb p)
    (fun p t ht => hasDerivAt_convexLogZ hw hv hB hwb hvb ht p)
    (fun t _ => memLp_convexLogZ hw hv hwb hvb t)
    (fun t _ => (memLp_convexLogZDeriv hw hv hB hvb t).integrable one_le_two) hδ hδs' hVt
  have hTint := intervalIntegral_integral_sideVar_le (ν := ν) (b := b) hw hv hB hwb hvb hs
  have hbd (r t : ℝ) (hr : s / 2 ≤ r) (ht : r ≤ t) : |G' t| ≤ N * (C / 2) := by
    refine (abs_integral_convexLogZDeriv_le hw hv hB hvb (by linarith : 0 < s / 2)
      (hr.trans ht)).trans (le_of_eq ?_)
    simp only [C, N]
    ring
  have hmono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : G' x ≤ G' y := by
    refine integral_mono ((memLp_convexLogZDeriv hw hv hB hvb x).integrable one_le_two)
      ((memLp_convexLogZDeriv hw hv hB hvb y).integrable one_le_two) fun p => ?_
    have h := (convexOn_convexLogZ (ν := ν) (b := b) hw hv hB hwb hvb p).monotoneOn_deriv
      (fun r hr => (hasDerivAt_convexLogZ hw hv hB hwb hvb hr p).differentiableAt)
      (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans_le hxy)) hxy
    rwa [(hasDerivAt_convexLogZ hw hv hB hwb hvb hx p).deriv,
      (hasDerivAt_convexLogZ hw hv hB hwb hvb (hx.trans_le hxy) p).deriv] at h
  set M := G' (2 * s + δ) - G' (s - δ) with hM
  have hM0 : 0 ≤ M := sub_nonneg.2 (hmono (by linarith) (by linarith))
  have hMC : M ≤ N * C := by
    have h1 := (abs_le.1 (hbd (s - δ) (s - δ) (by linarith) le_rfl)).1
    have h2 := (abs_le.1 (hbd (s / 2) (2 * s + δ) le_rfl (by linarith))).2
    have e : N * C = N * (C / 2) + N * (C / 2) := by ring
    linarith only [h1, h2, e, hM]
  have hTM : ∫ t in s..2 * s, T t ≤ M :=
    hTint.trans (sub_le_sub (hmono (by linarith) (by linarith)) (hmono (by linarith)
      (by linarith)))
  exact intervalIntegral_le_of_split hw hv hB hwb hvb hs hδ hM0 hMC hTM hWint

end ProbabilityTheory
