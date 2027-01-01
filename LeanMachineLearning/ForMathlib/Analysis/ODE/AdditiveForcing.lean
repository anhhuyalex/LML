/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.Analysis.ODE.Nonautonomous
public import TauCeti.Analysis.ODE.VariationOfConstants

/-!
# Differential equations with a rough additive forcing

The integral equation `x t = w t + ∫ u in 0..t, b (x u)` makes sense for a forcing `w` which is
only continuous, such as a starting point plus a Brownian path. It is then a stochastic
differential equation with additive noise, solved one path at a time: no stochastic integral is
needed. For a linear drift it is solved by variation of constants.

## Main results

* `ODE.existsUnique_eq_forcing_add_integral`: for a Lipschitz drift, a unique continuous solution
  on all of `ℝ`.
* `ODE.norm_sub_le_of_eq_forcing_add_integral`: the solution is Lipschitz in the forcing,
  uniformly on bounded time intervals.
* `ODE.measurable_of_eq_forcing_add_integral`: for a random forcing, the solution at each time is
  measurable.
* `ContinuousLinearMap.add_integral_exp_smul_eq_add_integral`: the formula for a linear drift.

## References

* The substitution `y = x - w` reduces the equation to the non-autonomous equation
  `y' = b (y + w t)`; see H. Doss, *Liens entre équations différentielles stochastiques et
  ordinaires*, Ann. Inst. H. Poincaré 13 (1977).
-/

public section

open intervalIntegral MeasureTheory NormedSpace Set Filter
open scoped NNReal Topology

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {b : E → E}
  {K : ℝ≥0}

/-- **Existence and uniqueness with additive forcing.** For a Lipschitz drift `b` and a continuous
forcing `w`, there is exactly one continuous `x` with `x t = w t + ∫ u in 0..t, b (x u)` for all
`t`. -/
theorem existsUnique_eq_forcing_add_integral (hb : LipschitzWith K b) {w : ℝ → E}
    (hw : Continuous w) :
    ∃! x : ℝ → E, Continuous x ∧ ∀ t, x t = w t + ∫ u in (0 : ℝ)..t, b (x u) := by
  have hvc (y : E) : Continuous fun t => b (y + w t) := hb.continuous.comp (by fun_prop)
  have hv (t : ℝ) : LipschitzWith K fun y => b (y + w t) :=
    .of_dist_le_mul fun y z => by
      simpa only [dist_add_right] using hb.dist_le_mul (y + w t) (z + w t)
  have hsol := nonautonomousSolution_eq_integral _ hvc hv 0 0
  have hyc := continuous_nonautonomousSolution_apply _ hvc hv 0 0
  set y := nonautonomousSolution (fun t z => b (z + w t)) hvc hv 0 0 with hy
  refine ⟨fun t => y t + w t, ⟨hyc.add hw, fun t => ?_⟩, fun z ⟨hzc, hz⟩ => ?_⟩
  · change y t + w t = w t + ∫ u in (0 : ℝ)..t, b (y u + w u)
    rw [hsol t, zero_add, add_comm]
  have hbz : Continuous fun u => b (z u) := hb.continuous.comp hzc
  have hd (t : ℝ) : HasDerivAt (fun t => z t - w t) (b ((z t - w t) + w t)) t := by
    have h : (fun t => z t - w t) = fun t => ∫ u in (0 : ℝ)..t, b (z u) := by
      ext s
      rw [hz s, add_sub_cancel_left]
    rw [h, sub_add_cancel]
    exact (hbz.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h := eq_nonautonomousSolution _ hvc hv hd 0
  have h0 : z 0 - w 0 = 0 := by rw [hz 0, integral_same, add_zero, sub_self]
  rw [h0, ← hy] at h
  ext t
  rw [← congrFun h t, sub_add_cancel]

/-- **Stability.** Solutions for two forcings that are within `ε` of each other between `0` and
`t` differ at time `t` by at most `ε e^{K |t|}`. -/
theorem norm_sub_le_of_eq_forcing_add_integral (hb : LipschitzWith K b) {w w' x x' : ℝ → E}
    (hxc : Continuous x) (hx'c : Continuous x')
    (hx : ∀ t, x t = w t + ∫ u in (0 : ℝ)..t, b (x u))
    (hx' : ∀ t, x' t = w' t + ∫ u in (0 : ℝ)..t, b (x' u)) {t ε : ℝ}
    (hw : ∀ s ∈ uIcc 0 t, ‖w s - w' s‖ ≤ ε) :
    ‖x t - x' t‖ ≤ ε * Real.exp (K * |t|) := by
  set y : ℝ → E := fun r =>
    (∫ u in (0 : ℝ)..r * t, b (x u)) - ∫ u in (0 : ℝ)..r * t, b (x' u) with hy
  have hxy (r : ℝ) : x (r * t) - x' (r * t) = y r + (w (r * t) - w' (r * t)) := by
    rw [hx, hx']
    exact add_sub_add_comm _ _ _ _ |>.trans (add_comm _ _)
  have hd (r : ℝ) : HasDerivAt y (t • (b (x (r * t)) - b (x' (r * t)))) r := by
    have h (z : ℝ → E) (hz : Continuous z) : HasDerivAt
        (fun r => ∫ u in (0 : ℝ)..r * t, b (z u)) (t • b (z (r * t))) r := by
      have h1 := ((hb.continuous.comp hz).integral_hasStrictDerivAt 0 (r * t)).hasDerivAt
      exact h1.scomp r (by simpa using (hasDerivAt_id r).mul_const t)
    rw [smul_sub]
    exact (h x hxc).sub (h x' hx'c)
  have hmem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : r * t ∈ uIcc 0 t := by
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht]
      exact ⟨mul_nonneg hr.1 ht, mul_le_of_le_one_left ht hr.2⟩
    · rw [uIcc_of_ge ht]
      exact ⟨le_mul_of_le_one_left ht hr.2, mul_nonpos_of_nonneg_of_nonpos hr.1 ht⟩
  have hbound (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
      ‖t • (b (x (r * t)) - b (x' (r * t)))‖ ≤ |t| * K * ‖y r‖ + |t| * K * ε := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc, mul_assoc]
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((hb.norm_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)) (abs_nonneg _)
    rw [hxy]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hw _ (hmem (Ico_subset_Icc_self hr))))
  have hy0 : ‖y 0‖ ≤ 0 := by simp [hy]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => (hd r).hasDerivWithinAt)
    hy0 hbound 1 (right_mem_Icc.2 zero_le_one)
  have hG : gronwallBound 0 (|t| * K) (|t| * K * ε) (1 - 0) + ε = ε * Real.exp (K * |t|) := by
    rw [sub_zero, mul_comm (K : ℝ)]
    by_cases h0 : |t| * (K : ℝ) = 0
    · simp [h0, gronwallBound_K0]
    · simp only [gronwallBound_of_K_ne_0 h0]
      rw [mul_one, mul_div_cancel_left₀ _ h0]
      ring
  have h1 := hxy 1
  rw [one_mul] at h1
  rw [h1, ← hG]
  exact (norm_add_le _ _).trans (add_le_add h (hw t right_mem_uIcc))

/-- **Measurability.** For a random continuous forcing `W`, the solution at time `t` is a
measurable function of the sample. -/
theorem measurable_of_eq_forcing_add_integral [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (hb : LipschitzWith K b) {W : Ω → C(ℝ, E)} (hW : Measurable W)
    {x : Ω → ℝ → E} (hxc : ∀ ω, Continuous (x ω))
    (hx : ∀ ω t, x ω t = W ω t + ∫ u in (0 : ℝ)..t, b (x ω u)) (t : ℝ) :
    Measurable fun ω => x ω t := by
  choose F hF _ using fun w : C(ℝ, E) =>
    existsUnique_eq_forcing_add_integral hb w.continuous
  have e : (fun ω => x ω t) = (fun w => F w t) ∘ W := by
    ext ω
    exact congrFun ((existsUnique_eq_forcing_add_integral hb (W ω).continuous).unique
      ⟨hxc ω, hx ω⟩ (hF (W ω))) t
  rw [e]
  refine (continuous_iff_continuousAt.2 fun w => ?_).measurable.comp hW
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  set ε := δ / (2 * Real.exp (K * |t|)) with hε
  have hε0 : 0 < ε := by positivity
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 w)) (uIcc 0 t) isCompact_uIcc
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε0] with w' hw'
  have h := norm_sub_le_of_eq_forcing_add_integral hb (hF w').1 (hF w).1 (hF w').2 (hF w).2
    (t := t) (ε := ε) fun s hs => by
      rw [← dist_eq_norm, dist_comm]
      exact (hw' s hs).le
  rw [dist_eq_norm]
  refine h.trans_lt ?_
  have e' : ε * Real.exp (K * |t|) = δ / 2 := by
    rw [hε]
    field_simp
  rw [e']
  exact half_lt_self hδ

end ODE

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The solution of a linear equation with continuous additive forcing**: the curve
`x t = w t + ∫₀ᵗ e^((t - s) L) (L (w s)) ds` satisfies `x t = w t + ∫₀ᵗ L (x u) du`. -/
theorem add_integral_exp_smul_eq_add_integral (L : E →L[ℝ] E) {w : ℝ → E} (hw : Continuous w)
    {x : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ u ∈ Icc (0 : ℝ) t, x u = w u + ∫ s in (0 : ℝ)..u, exp ((u - s) • L) (L (w s))) :
    x t = w t + ∫ u in (0 : ℝ)..t, L (x u) := by
  have h := TauCeti.integral_propagator_apply_eq (𝕜 := ℝ) (P := fun _ => L)
    (F := fun s => L (w s)) (a := 0) (b := t) (t₀ := 0) (t := t)
    continuousOn_const.integrableOn_Icc (L.continuous.comp hw).continuousOn.integrableOn_Icc
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  simp only [TauCeti.propagator_const, RCLike.ofReal_real_eq_id, id_eq] at h
  rw [hx t ⟨ht, le_rfl⟩, h]
  congr 1
  refine integral_congr fun u hu => ?_
  rw [uIcc_of_le ht] at hu
  rw [hx u hu, map_add, add_comm]

end ContinuousLinearMap

end
