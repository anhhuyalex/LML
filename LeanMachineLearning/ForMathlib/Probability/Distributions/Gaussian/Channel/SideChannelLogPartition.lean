/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianMomentBound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OverlapSideChannel
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance

/-!
# The log-partition function along a Gaussian side channel

A separable Gaussian channel with base observations `b_k w_k(ξ) + z_k` has the side observations
`√t v_j(ξ) + z'_j`, `j ∈ ι`. This file differentiates its log-partition function twice in `t`.
After adding `-B √t ∑_j |z'_j|` it is convex in `t`, and its second derivative dominates the
posterior variance of the derivative in `t` of the energy.

## Main results

* `ProbabilityTheory.convexOn_separableLogZ_sumElim_sqrt_sub`: the convexity in `t`.

The other declarations are private. They are the first half of the proof of
`ProbabilityTheory.intervalIntegral_integral_quenchedPosterior_sq_sideOverlap_sub_le` in
`SideChannelConcentration.lean`, which reads them with `import all`.

## References

* J. Barbier, *Overlap matrix concentration in optimal Bayesian inference*, Inf. Inference
  (2020), arXiv:1904.02808.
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
    (t : ℝ) (p : α × (K ⊕ ι → ℝ)) : Measurable (sideEnergy b w v t p) := by
  -- elaborated before it is unified with the goal, which is much cheaper
  have h := (measurable_sideEnergy_joint (b := b) hw hv).comp (measurable_prodMk_left (x := (t, p)))
  exact h

omit [Fintype K] in
private theorem measurable_sideDrift (hv : ∀ j, Measurable (v j)) (t : ℝ)
    (p : α × (K ⊕ ι → ℝ)) : Measurable (sideDrift v t p) := by
  have h := (measurable_sideDrift_joint (K := K) hv).comp (measurable_prodMk_left (x := (t, p)))
  exact h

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
    rw [abs_div, abs_neg, abs_of_pos (show 0 < 4 * t * √t by positivity)]
    simp only [sideNoise, Finset.mul_sum]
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

/-- **The log-partition function along a side channel, made convex.** For features bounded by `B`,
the log-partition function minus `B √t ∑_j |z_j|`, where `z_j` are the noises of the side channel,
is convex in the signal-to-noise ratio `t > 0`, for every signal and noise. -/
theorem convexOn_separableLogZ_sumElim_sqrt_sub (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hwb : ∀ k x, |w k x| ≤ B)
    (hvb : ∀ j x, |v j x| ≤ B) (ξ : α) (z : K ⊕ ι → ℝ) :
    ConvexOn ℝ (Ioi 0) fun t => separableLogZ ν (Sum.elim b fun _ => √t) (Sum.elim w v) ξ z -
      B * √t * ∑ j, |z (.inr j)| :=
  (convexOn_convexLogZ hw hv hB hwb hvb (ξ, z)).congr fun t _ =>
    congrArg (· - _) (separableLogZ_eq t (ξ, z)).symm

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
  have he := (measurable_sideEnergy_joint (b := b) hw hv).comp h
  have hY := (measurable_sideDrift_joint hv).comp h
  exact measurable_integral_tilted_dep (μ := ν) (e := sideEnergy b w v t) (Y := sideDrift v t) he hY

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

end ProbabilityTheory
