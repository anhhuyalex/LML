/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.Analysis.ODE.Nonautonomous
public import TauCeti.Analysis.ODE.VariationOfConstants
import LeanMachineLearning.ForMathlib.Analysis.ODE.ForwardExistenceOfCompact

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
* `ODE.existsUnique_forward_eq_forcing_add_integral`: on `[0, ∞)`, the same for a locally
  Lipschitz drift which is one-sided Lipschitz, `⟪b u - b v, u - v⟫ ≤ c ‖u - v‖²`, on a finite
  dimensional inner product space. This covers `b = -∇U` for a semiconvex `U` such as the double
  well, which is not globally Lipschitz.
* `ODE.measurable_of_forward_eq_forcing_add_integral`: its measurability.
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

section OneSided

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : E → E} {c : ℝ}

/-- **Gronwall estimate for a one-sided Lipschitz drift.** Let `y' = b (y + w)` and
`z' = b (z + w) - e` on `[0, t]`, with `‖e‖ ≤ δ` and `⟪b u - b v, u - v⟫ ≤ c ‖u - v‖²`. Then
`‖y t - z t‖²` is bounded by Gronwall's bound with rate `2 |c| + 1` and source `δ²`. -/
theorem norm_sub_sq_le_gronwallBound_of_inner_le
    (hb : ∀ u v, ⟪b u - b v, u - v⟫_ℝ ≤ c * ‖u - v‖ ^ 2) {y z w e : ℝ → E} {t δ : ℝ}
    (ht : 0 ≤ t) (hyc : ContinuousOn y (Icc 0 t)) (hzc : ContinuousOn z (Icc 0 t))
    (hy : ∀ s ∈ Ico 0 t, HasDerivWithinAt y (b (y s + w s)) (Ici s) s)
    (hz : ∀ s ∈ Ico 0 t, HasDerivWithinAt z (b (z s + w s) - e s) (Ici s) s)
    (he : ∀ s ∈ Ico 0 t, ‖e s‖ ≤ δ) :
    ‖y t - z t‖ ^ 2 ≤ gronwallBound (‖y 0 - z 0‖ ^ 2) (2 * |c| + 1) (δ ^ 2) t := by
  have hd s (hs : s ∈ Ico 0 t) := ((hy s hs).sub (hz s hs)).norm_sq
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := fun s => ‖y s - z s‖ ^ 2)
    (f' := fun s => 2 * ⟪y s - z s, b (y s + w s) - (b (z s + w s) - e s)⟫_ℝ)
    (δ := ‖y 0 - z 0‖ ^ 2) (K := 2 * |c| + 1) (ε := δ ^ 2) (a := 0) (b := t)
    ((hyc.sub hzc).norm.pow 2) (fun s hs _ hr => (hd s hs).liminf_right_slope_le hr) le_rfl
    fun s hs => ?_
  · simpa using h t (right_mem_Icc.2 ht)
  set d := y s - z s with hd'
  have h1 : ⟪d, b (y s + w s) - b (z s + w s)⟫_ℝ ≤ |c| * ‖d‖ ^ 2 := by
    have := hb (y s + w s) (z s + w s)
    rw [add_sub_add_right_eq_sub, ← hd', real_inner_comm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))
  have h2 : ⟪d, e s⟫_ℝ ≤ ‖d‖ * δ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (he s hs) (norm_nonneg _))
  rw [← sub_add, inner_add_right]
  nlinarith [two_mul_le_add_sq ‖d‖ δ]

/-- A solution of `x t = w t + ∫₀ᵗ b (x u)` for `t ≥ 0` has `(x - w)' = b x` from the right. -/
private lemma hasDerivWithinAt_sub_forcing [CompleteSpace E] (hb : Continuous b) {w x : ℝ → E}
    (hxc : Continuous x) (hx : ∀ t, 0 ≤ t → x t = w t + ∫ u in (0 : ℝ)..t, b (x u)) {s : ℝ}
    (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => x t - w t) (b ((x s - w s) + w s)) (Ici s) s := by
  have h := ((hb.comp hxc).integral_hasStrictDerivAt 0 s).hasDerivAt.hasDerivWithinAt
    (s := Ici s)
  have e : EqOn (fun t => x t - w t) (fun t => ∫ u in (0 : ℝ)..t, b (x u)) (Ici s) :=
    fun t ht => by simp [hx t (hs.trans ht)]
  rw [sub_add_cancel]
  exact h.congr e (e self_mem_Ici)

/-- Two solutions, with forcings `w` and `w'`: the difference of `x - w` and `x' - w'` is controlled
by the change of the drift along `x'` under the change of forcing. -/
private lemma norm_sub_forcing_sq_le [CompleteSpace E] (hbc : Continuous b)
    (hb : ∀ u v, ⟪b u - b v, u - v⟫_ℝ ≤ c * ‖u - v‖ ^ 2) {w w' x x' : ℝ → E}
    (hwc : Continuous w) (hw'c : Continuous w') (hxc : Continuous x) (hx'c : Continuous x')
    (hx : ∀ t, 0 ≤ t → x t = w t + ∫ u in (0 : ℝ)..t, b (x u))
    (hx' : ∀ t, 0 ≤ t → x' t = w' t + ∫ u in (0 : ℝ)..t, b (x' u)) {t δ : ℝ} (ht : 0 ≤ t)
    (hδ : ∀ s ∈ Ico 0 t, ‖b (x' s - w' s + w s) - b (x' s)‖ ≤ δ) :
    ‖(x t - w t) - (x' t - w' t)‖ ^ 2 ≤ gronwallBound 0 (2 * |c| + 1) (δ ^ 2) t := by
  have h := norm_sub_sq_le_gronwallBound_of_inner_le hb (y := fun s => x s - w s)
    (z := fun s => x' s - w' s) (w := w) (e := fun s => b (x' s - w' s + w s) - b (x' s)) ht
    (hxc.sub hwc).continuousOn (hx'c.sub hw'c).continuousOn
    (fun s hs => hasDerivWithinAt_sub_forcing hbc hxc hx hs.1)
    (fun s hs => by
      simpa only [sub_sub_cancel, sub_add_cancel] using
        hasDerivWithinAt_sub_forcing hbc hx'c hx' hs.1) hδ
  have h0 : x 0 - w 0 - (x' 0 - w' 0) = 0 := by simp [hx 0 le_rfl, hx' 0 le_rfl]
  simpa only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h

variable [ProperSpace E]

/-- Forward existence of `y' = b (y + w t)`, `y 0 = 0`, for a one-sided Lipschitz drift. -/
private lemma exists_forward_of_inner_le (hbl : LocallyLipschitz b)
    (hb : ∀ u v, ⟪b u - b v, u - v⟫_ℝ ≤ c * ‖u - v‖ ^ 2) {w : ℝ → E} (hw : Continuous w) :
    ∃ y : ℝ → E, y 0 = 0 ∧ ∀ t, 0 ≤ t → HasDerivAt y (b (y t + w t)) t := by
  have hcont : Continuous fun p : ℝ × E => b (p.2 + w p.1) := hbl.continuous.comp (by fun_prop)
  have hL : ∀ p ∈ (univ : Set ℝ) ×ˢ (univ : Set E), ∃ (C : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith C (fun x => b (x + w r)) {x | (r, x) ∈ s} := by
    intro p _
    obtain ⟨C, t, ht, hlip⟩ := hbl (p.2 + w p.1)
    have hc : Continuous fun q : ℝ × E => q.2 + w q.1 := by fun_prop
    refine ⟨C, (fun q : ℝ × E => q.2 + w q.1) ⁻¹' t, hc.continuousAt ht, fun r x hx y hy => ?_⟩
    simpa only [edist_add_right] using hlip hx hy
  have hbound (T : ℝ) : ∃ K : Set E, IsCompact K ∧ K ⊆ univ ∧ ∀ (u : ℝ → E) (t : ℝ), 0 ≤ t →
      t ≤ T → u 0 = 0 → (∀ s ∈ Icc 0 t, u s ∈ univ ∧ HasDerivAt u (b (u s + w s)) s) →
      u t ∈ K := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
      (hbl.continuous.comp hw).continuousOn
    refine ⟨Metric.closedBall 0 (Real.sqrt (gronwallBound 0 (2 * |c| + 1) (M ^ 2) T)),
      isCompact_closedBall _ _, subset_univ _, fun u t ht htT hu0 hu => ?_⟩
    have h := norm_sub_sq_le_gronwallBound_of_inner_le hb (y := u) (z := fun _ => 0) (w := w)
      (e := fun s => b (w s)) (δ := M) ht
      (fun s hs => (hu s hs).2.continuousAt.continuousWithinAt) continuousOn_const
      (fun s hs => (hu s (Ico_subset_Icc_self hs)).2.hasDerivWithinAt)
      (fun s _ => by simpa using hasDerivWithinAt_const (c := (0 : E)) (x := s) (s := Ici s))
      fun s hs => hM s ⟨hs.1, hs.2.le.trans htT⟩
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [hu0] at h
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact h.trans (gronwallBound_mono le_rfl (sq_nonneg _) (by positivity) htT)
  obtain ⟨y, h0, hy⟩ := exists_forall_nonneg_hasDerivAt_of_forall_isCompact
    (F := fun t x => b (x + w t)) isOpen_univ hcont.continuousOn hL (mem_univ 0) hbound
  exact ⟨y, h0, fun t ht => (hy t ht).2⟩

/-- **Existence and uniqueness with additive forcing, one-sided Lipschitz drift.** Let `b` be
locally Lipschitz with `⟪b u - b v, u - v⟫ ≤ c ‖u - v‖²`, and `w` continuous. Then there is a
continuous `x` with `x t = w t + ∫₀ᵗ b (x u)` for `t ≥ 0`, and every other one agrees with it on
`[0, ∞)`. The drift need not be globally Lipschitz. -/
theorem existsUnique_forward_eq_forcing_add_integral (hbl : LocallyLipschitz b)
    (hb : ∀ u v, ⟪b u - b v, u - v⟫_ℝ ≤ c * ‖u - v‖ ^ 2) {w : ℝ → E} (hw : Continuous w) :
    ∃ x : ℝ → E, Continuous x ∧ (∀ t, 0 ≤ t → x t = w t + ∫ u in (0 : ℝ)..t, b (x u)) ∧
      ∀ x' : ℝ → E, Continuous x' →
        (∀ t, 0 ≤ t → x' t = w t + ∫ u in (0 : ℝ)..t, b (x' u)) → EqOn x' x (Ici 0) := by
  obtain ⟨y, hy0, hy⟩ := exists_forward_of_inner_le hbl hb hw
  have hyc : Continuous fun t => y (max t 0) :=
    (show ContinuousOn y (Ici 0) from fun t ht => (hy t ht).continuousAt.continuousWithinAt)
      |>.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  set x : ℝ → E := fun t => y (max t 0) + w t with hx
  have hxc : Continuous x := hyc.add hw
  have hxeq (t : ℝ) (ht : 0 ≤ t) : x t = w t + ∫ u in (0 : ℝ)..t, b (x u) := by
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt y (b (x s)) s := by
      intro s hs
      rw [uIcc_of_le ht] at hs
      simpa only [hx, max_eq_left hs.1] using hy s hs.1
    rw [integral_eq_sub_of_hasDerivAt hd
      ((hbl.continuous.comp hxc).intervalIntegrable _ _), hy0, sub_zero, add_comm]
    simp only [hx, max_eq_left ht]
  refine ⟨x, hxc, hxeq, fun x' hx'c hx' t ht => ?_⟩
  have h := norm_sub_forcing_sq_le hbl.continuous hb hw hw hx'c hxc hx' hxeq (δ := 0) ht
    fun s _ => by simp
  rw [zero_pow two_ne_zero, gronwallBound_ε0_δ0, sub_sub_sub_cancel_right] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (h.antisymm (sq_nonneg _))))

/-- The solution at time `t` depends continuously on the forcing, for the topology of uniform
convergence on compact sets. -/
private lemma tendsto_of_forward_eq_forcing_add_integral (hbl : LocallyLipschitz b)
    (hb : ∀ u v, ⟪b u - b v, u - v⟫_ℝ ≤ c * ‖u - v‖ ^ 2) {F : C(ℝ, E) → ℝ → E}
    (hwc : ∀ w : C(ℝ, E), Continuous w) (hFc : ∀ w, Continuous (F w))
    (hF : ∀ (w : C(ℝ, E)) t, 0 ≤ t → F w t = w t + ∫ u in (0 : ℝ)..t, b (F w u))
    (w : C(ℝ, E)) {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun w' => F w' t) (𝓝 w) (𝓝 (F w t)) := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    ((hFc w).sub (hwc w)).continuousOn
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    (hwc w).continuousOn
  obtain ⟨L, hL⟩ := (hbl.locallyLipschitzOn (s := Metric.closedBall (0 : E) (R + S + 1)))
    |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 w)) (Icc 0 t) isCompact_Icc
  have hG : Tendsto (fun ε : ℝ => Real.sqrt (gronwallBound 0 (2 * |c| + 1) ((L * ε) ^ 2) t) + ε)
      (𝓝 0) (𝓝 0) := by
    have hK : (2 * |c| + 1) ≠ 0 := by positivity
    have h : Continuous fun ε : ℝ =>
        Real.sqrt (gronwallBound 0 (2 * |c| + 1) ((L * ε) ^ 2) t) + ε := by
      simp only [gronwallBound_of_K_ne_0 hK]
      fun_prop
    simpa [gronwallBound_ε0_δ0] using h.tendsto 0
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨ε, ⟨hεη, hε1⟩, hε0⟩ : ∃ ε, (Real.sqrt (gronwallBound 0 (2 * |c| + 1) ((L * ε) ^ 2) t)
      + ε < η ∧ ε < 1) ∧ ε ∈ Ioi (0 : ℝ) :=
    ((((hG.eventually_lt_const hη).and (eventually_lt_nhds one_pos)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] 0)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε0] with w' hw'
  have hww (s : ℝ) (hs : s ∈ Icc 0 t) : ‖w' s - w s‖ ≤ ε := by
    rw [← dist_eq_norm, dist_comm]
    exact (hw' s hs).le
  have h := norm_sub_forcing_sq_le hbl.continuous hb (hwc w') (hwc w) (hFc w') (hFc w) (hF w')
    (hF w) (δ := L * ε) ht fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      have hmem (v : E) (hv : ‖v - w s‖ ≤ 1) :
          F w s - w s + v ∈ Metric.closedBall (0 : E) (R + S + 1) := by
        rw [mem_closedBall_zero_iff]
        have e : F w s - w s + v = (F w s - w s) + w s + (v - w s) := by abel
        rw [e]
        exact norm_add₃_le.trans (add_le_add (add_le_add (hR s hs') (hS s hs')) hv)
      have h2 := hL.norm_sub_le (hmem _ ((hww s hs').trans hε1.le)) (hmem (w s) (by simp))
      have e : F w s - w s + w' s - F w s = w' s - w s := by abel
      rw [sub_add_cancel, e] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (hww s hs') L.coe_nonneg)
  rw [dist_eq_norm]
  have e : F w' t - F w t = ((F w' t - w' t) - (F w t - w t)) + (w' t - w t) := by abel
  rw [e]
  exact (norm_add_le _ _).trans_lt
    ((add_le_add (Real.le_sqrt_of_sq_le h) (hww t (right_mem_Icc.2 ht))).trans_lt hεη)

/-- **Measurability**, one-sided Lipschitz drift: for a random continuous forcing `W`, a solution at
time `t ≥ 0` is a measurable function of the sample. -/
theorem measurable_of_forward_eq_forcing_add_integral [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (hbl : LocallyLipschitz b)
    (hb : ∀ u v, ⟪b u - b v, u - v⟫_ℝ ≤ c * ‖u - v‖ ^ 2) {W : Ω → C(ℝ, E)} (hW : Measurable W)
    {x : Ω → ℝ → E} (hxc : ∀ ω, Continuous (x ω))
    (hx : ∀ ω t, 0 ≤ t → x ω t = W ω t + ∫ u in (0 : ℝ)..t, b (x ω u)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable fun ω => x ω t := by
  choose F hFc hF hFu using fun w : C(ℝ, E) =>
    existsUnique_forward_eq_forcing_add_integral hbl hb w.continuous
  have e : (fun ω => x ω t) = (fun w => F w t) ∘ W :=
    funext fun ω => hFu (W ω) (x ω) (hxc ω) (hx ω) ht
  rw [e]
  refine (continuous_iff_continuousAt.2 fun w => ?_).measurable.comp hW
  exact tendsto_of_forward_eq_forcing_add_integral hbl hb (fun w => w.continuous) hFc hF w ht

end OneSided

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
