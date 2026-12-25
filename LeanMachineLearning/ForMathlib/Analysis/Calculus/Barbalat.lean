/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Barbălat's lemma

Two forms of the lemma of I. Barbălat, *Systèmes d'équations différentielles d'oscillations non
linéaires*, Rev. Math. Pures Appl. 4 (1959), used to pass from a Lyapunov function to convergence.

## Main results

* `tendsto_zero_of_uniformContinuousOn_of_integrableOn_Ioi`: a uniformly continuous integrable
  function on a half line tends to `0`.
* `tendsto_zero_of_hasDerivAt_of_uniformContinuousOn`: if `f` converges and `f'` is uniformly
  continuous, then `f'` tends to `0`.
* `integrableOn_Ioi_of_hasDerivAt_neg`: the dissipation of a function bounded below is integrable.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- **Barbălat's lemma.** A function which is uniformly continuous on `[a, ∞)` and integrable on
`(a, ∞)` tends to `0`. -/
theorem tendsto_zero_of_uniformContinuousOn_of_integrableOn_Ioi {f : ℝ → E} {a : ℝ}
    (hf : UniformContinuousOn f (Ici a)) (hint : IntegrableOn f (Ioi a)) :
    Tendsto f atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 hf (ε / 2) (half_pos hε)
  have htail : Tendsto (fun t => ∫ s in Ioi t, ‖f s‖) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (b := id) tendsto_id
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htail (ε / 2 * (δ / 2)) (by positivity)
  refine ⟨max N a, fun t ht => ?_⟩
  rw [dist_zero_right]
  by_contra h
  have hta : a ≤ t := (le_max_right _ _).trans ht
  have hnorm : IntegrableOn (fun s => ‖f s‖) (Ioi a) := Integrable.norm hint
  have hsub : Ioc t (t + δ / 2) ⊆ Ioi a := fun s hs => hta.trans_lt hs.1
  have hlow : ∀ s ∈ Ioc t (t + δ / 2), ε / 2 ≤ ‖f s‖ := fun s hs => by
    have hd : dist t s < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hs.1)]
      linarith [hs.2]
    have h' := huc t hta s (hta.trans hs.1.le) hd
    rw [dist_eq_norm] at h'
    linarith [norm_sub_norm_le (f t) (f s), not_lt.1 h]
  have h1 : ε / 2 * (δ / 2) ≤ ∫ s in Ioc t (t + δ / 2), ‖f s‖ := by
    have hm := setIntegral_ge_of_const_le_real measurableSet_Ioc (measure_Ioc_lt_top.ne) hlow
      (hnorm.mono_set hsub)
    rwa [Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left] at hm
  have h2 : ∫ s in Ioc t (t + δ / 2), ‖f s‖ ≤ ∫ s in Ioi t, ‖f s‖ :=
    setIntegral_mono_set (hnorm.mono_set (Ioi_subset_Ioi hta))
      (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ hs => hs.1)
  have h3 := hN t ((le_max_left _ _).trans ht)
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h3
  linarith

/-- **Barbălat's lemma, derivative form.** If `f` has a limit at infinity and its derivative is
uniformly continuous on `[a, ∞)`, then the derivative tends to `0`. -/
theorem tendsto_zero_of_hasDerivAt_of_uniformContinuousOn {f f' : ℝ → E} {a : ℝ} {L : E}
    (hf : ∀ t ∈ Ici a, HasDerivAt f (f' t) t) (hf' : UniformContinuousOn f' (Ici a))
    (hlim : Tendsto f atTop (𝓝 L)) : Tendsto f' atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 hf' (ε / 2) (half_pos hε)
  have hdiff : Tendsto (fun t => f (t + δ / 2) - f t) atTop (𝓝 0) := by
    simpa using (hlim.comp (tendsto_atTop_add_const_right _ (δ / 2) tendsto_id)).sub hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdiff (ε / 2 * (δ / 2)) (by positivity)
  refine ⟨max N a, fun t ht => ?_⟩
  rw [dist_zero_right]
  by_contra h
  have hta : a ≤ t := (le_max_right _ _).trans ht
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => f s - s • f' t)
    (f' := fun s => f' s - f' t) (C := ε / 2) (a := t) (b := t + δ / 2)
    (fun s hs => by
      have hd := (hf s (hta.trans hs.1)).sub ((hasDerivAt_id s).smul_const (f' t))
      rw [one_smul] at hd
      exact hd.hasDerivWithinAt)
    (fun s hs => by
      have hd : dist s t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
        linarith [hs.2]
      rw [← dist_eq_norm]
      exact (huc s (hta.trans hs.1) t hta hd).le)
    (t + δ / 2) (right_mem_Icc.2 (by linarith))
  have e : f (t + δ / 2) - (t + δ / 2) • f' t - (f t - t • f' t)
      = (f (t + δ / 2) - f t) - (δ / 2) • f' t := by
    rw [add_smul]
    abel
  rw [e, add_sub_cancel_left] at hmv
  have h3 := hN t ((le_max_left _ _).trans ht)
  rw [dist_zero_right] at h3
  have h4 := norm_sub_norm_le ((δ / 2) • f' t) (f (t + δ / 2) - f t)
  rw
    [norm_sub_rev ((δ / 2) • f' t), norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ δ /
      2)] at h4
  nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) (by positivity : (0 : ℝ) ≤ δ / 2)]

/-- If a nonincreasing function which is bounded below has the derivative `-d` on `[0, ∞)` with
`d ≥ 0`, then `d` is integrable there. -/
theorem integrableOn_Ioi_of_hasDerivAt_neg {V d : ℝ → ℝ} {m : ℝ}
    (hV : ∀ t ∈ Ici (0 : ℝ), HasDerivAt V (-d t) t) (hd : ∀ t ∈ Ici (0 : ℝ), 0 ≤ d t)
    (hm : ∀ t ∈ Ici (0 : ℝ), m ≤ V t) : IntegrableOn d (Ioi 0) := by
  have hanti : AntitoneOn V (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hV t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hV t (interior_subset ht)).hasDerivWithinAt)
      fun t ht => neg_nonpos.2 (hd t (interior_subset ht))
  have hmono : Antitone fun t => V (max t 0) := fun s t hst =>
    hanti (le_max_right _ _) (le_max_right _ _) (max_le_max hst le_rfl)
  have hbdd : BddBelow (range fun t => V (max t 0)) :=
    ⟨m, forall_mem_range.2 fun t => hm _ (le_max_right _ _)⟩
  have hlim : Tendsto V atTop (𝓝 (⨅ t, V (max t 0))) := by
    refine (tendsto_atTop_ciInf hmono hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [max_eq_left ht]
  have h := integrableOn_Ioi_deriv_of_nonpos' hV (fun t ht => neg_nonpos.2 (hd t (le_of_lt ht)))
    hlim
  simpa only [Pi.neg_def, neg_neg] using h.neg
