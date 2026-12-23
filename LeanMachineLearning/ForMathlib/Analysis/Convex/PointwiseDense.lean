/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Continuous

/-!
# Convergence of convex functions on a dense set

If convex functions on an open interval converge on a dense subset of the interval to a continuous
function, then they converge at every point of the interval. So a statement that holds almost surely
for each point of the interval holds almost surely for all points at once.

## Main results

* `ConvexOn.tendsto_of_forall_mem_dense`.

## References

* R. T. Rockafellar, *Convex Analysis*, Theorem 10.8.
-/

public section

open Filter Set Topology

/-- **Pointwise convergence of convex functions from a dense set.** Let the functions `F i` be
convex on the open convex set `D ⊆ ℝ` and let `f` be continuous on `D`. If `F i t → f t` for all `t`
in `D ∩ S` with `S` dense, then `F i t → f t` for all `t ∈ D`. -/
theorem ConvexOn.tendsto_of_forall_mem_dense {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    {D S : Set ℝ} (hD : IsOpen D) (hF : ∀ᶠ i in l, ConvexOn ℝ D (F i)) (hf : ContinuousOn f D)
    (hS : Dense S) (h : ∀ t ∈ D ∩ S, Tendsto (fun i => F i t) l (𝓝 (f t))) {t : ℝ} (ht : t ∈ D) :
    Tendsto (fun i => F i t) l (𝓝 (f t)) := by
  have hcont := hf.continuousAt (hD.mem_nhds ht)
  -- every neighbourhood of `t` has points of `D ∩ S` on both sides
  have hright {U : Set ℝ} (hU : U ∈ 𝓝 t) : ∃ q ∈ D ∩ S, t < q ∧ q ∈ U := by
    obtain ⟨u, v, htuv, huv⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem (hD.mem_nhds ht) hU)
    obtain ⟨q, hqS, hq⟩ := hS.exists_between htuv.2
    have h := huv ⟨htuv.1.trans hq.1, hq.2⟩
    exact ⟨q, ⟨h.1, hqS⟩, hq.1, h.2⟩
  have hleft {U : Set ℝ} (hU : U ∈ 𝓝 t) : ∃ p ∈ D ∩ S, p < t ∧ p ∈ U := by
    obtain ⟨u, v, htuv, huv⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem (hD.mem_nhds ht) hU)
    obtain ⟨q, hqS, hq⟩ := hS.exists_between htuv.1
    have h := huv ⟨hq.1, hq.2.trans htuv.2⟩
    exact ⟨q, ⟨h.1, hqS⟩, hq.2, h.2⟩
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · -- compare `F i q` with the values at `t` and at a fixed point `r > q`
    obtain ⟨r, hr, htr, -⟩ := hright univ_mem
    have hlim : Tendsto (fun q => (f q - (q - t) / (r - t) * f r) - b * (1 - (q - t) / (r - t)))
        (𝓝 t) (𝓝 (f t - b)) := by
      have h0 : Tendsto (fun q : ℝ => (q - t) / (r - t)) (𝓝 t) (𝓝 0) := by
        simpa using ((continuous_id.sub (continuous_const (y := t))).div_const (r - t)).tendsto t
      simpa using (hcont.tendsto.sub (h0.mul_const (f r))).sub ((h0.const_sub 1).const_mul b)
    obtain ⟨q, hq, htq, hqU, hqr⟩ := hright (inter_mem
      (hlim.eventually_const_lt (sub_pos.2 hb)) (Iio_mem_nhds htr))
    set s := (q - t) / (r - t) with hs
    have hrt : 0 < r - t := sub_pos.2 htr
    have hs0 : 0 < s := div_pos (sub_pos.2 htq) hrt
    have hs1 : s < 1 := (div_lt_one hrt).2 (by linarith [show q < r from hqr])
    have hqU : 0 < f q - s * f r - b * (1 - s) := hqU
    filter_upwards [hF, (((h q hq).sub ((h r hr).const_mul s)).sub_const (b * (1 - s))
      ).eventually_const_lt hqU] with i hi hlt
    have h1 := hi.2 ht hr.1 (sub_pos.2 hs1).le hs0.le (by ring)
    have h2 : (1 - s) • t + s • r = q := by
      simp only [smul_eq_mul, hs]
      field_simp
      ring
    rw [h2, smul_eq_mul, smul_eq_mul] at h1
    exact lt_of_mul_lt_mul_left (by linarith) (sub_pos.2 hs1).le
  · obtain ⟨p, hp, hpt, hpU⟩ := hleft (hcont.eventually_lt_const hb)
    obtain ⟨q, hq, htq, hqU⟩ := hright (hcont.eventually_lt_const hb)
    filter_upwards [hF, (h p hp).eventually_lt_const hpU, (h q hq).eventually_lt_const hqU]
      with i hi h1 h2
    exact (hi.le_max_of_mem_Icc hp.1 hq.1 ⟨hpt.le, htq.le⟩).trans_lt (max_lt h1 h2)
