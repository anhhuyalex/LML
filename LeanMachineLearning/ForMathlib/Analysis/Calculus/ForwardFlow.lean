/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.ODE.GlobalSolution
import LeanMachineLearning.ForMathlib.Topology.Order.ContinuousInduction
import TauCeti.Analysis.ODE.ExistUnique

/-!
# The forward flow of a field that is Lipschitz on balls

Let `V` be a vector field on a Banach space that is Lipschitz on every ball. Solutions of
`x' = V x` can blow up in finite time. If an a priori bound excludes this for positive times, then
the solutions exist on `[0, ∞)` and depend continuously on the starting point and the time.

The proof composes `V` with a Lipschitz retraction onto a large ball. The new field is Lipschitz on
the whole space, so Tau Ceti's `ODE.globalSolution` applies to it. The a priori bound and continuous
induction (`le_of_forall_bootstrap`) show that its solutions stay in the ball for a given time, and
there they solve the original equation. The solutions for different balls agree by uniqueness.

## Main results

* `exists_lipschitzWith_eq_on_ball`: a map that is Lipschitz on a ball agrees there with a map that
  is Lipschitz on the whole space.
* `forwardFlow_unique`: uniqueness of solutions on `[0, ∞)`.
* `exists_forward_flow`: existence and continuity of the forward flow under an a priori bound.
-/

public section

open Set Metric
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `x ↦ (A / max A ‖x‖) • x`, which is the identity on the ball of radius `A > 0` and
projects the other points radially to the sphere, is `2`-Lipschitz. -/
theorem norm_smul_sub_smul_le_two_mul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ} (hA : 0 < A) (x y : E) :
    ‖(A / max A ‖x‖) • x - (A / max A ‖y‖) • y‖ ≤ 2 * ‖x - y‖ := by
  have hx : 0 < max A ‖x‖ := hA.trans_le (le_max_left _ _)
  have hy : 0 < max A ‖y‖ := hA.trans_le (le_max_left _ _)
  have hc : ‖A / max A ‖x‖‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one hx).2 (le_max_left _ _)
  have h1 : ‖(A / max A ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have h2 : ‖(A / max A ‖x‖ - A / max A ‖y‖) • y‖ ≤ ‖x - y‖ := by
    have h3 : ‖max A ‖y‖ - max A ‖x‖‖ ≤ ‖x - y‖ := by
      rw [norm_sub_rev, max_comm A, max_comm A]
      exact (abs_max_sub_max_le_abs ‖x‖ ‖y‖ A).trans (abs_norm_sub_norm_le x y)
    have h4 : A / max A ‖x‖ - A / max A ‖y‖ =
        A / max A ‖x‖ * ((max A ‖y‖ - max A ‖x‖) / max A ‖y‖) := by field_simp
    rw [h4, mul_smul, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
    rw [norm_smul, norm_div, Real.norm_of_nonneg hy.le]
    rw [div_mul_eq_mul_div, div_le_iff₀ hy]
    gcongr
    exact le_max_right _ _
  have h5 : (A / max A ‖x‖) • x - (A / max A ‖y‖) • y =
      (A / max A ‖x‖) • (x - y) + (A / max A ‖x‖ - A / max A ‖y‖) • y := by module
  rw [h5, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Extension from a ball.** A map that is `K`-Lipschitz on the ball of radius `A` around `0`
agrees there with a map that is Lipschitz on the whole space. -/
theorem exists_lipschitzWith_eq_on_ball {F : Type*} [SeminormedAddCommGroup F] {V : E → F}
    {A K : ℝ} (hK : 0 ≤ K)
    (hV : ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A → ‖V x - V y‖ ≤ K * ‖x - y‖) :
    ∃ (W : E → F) (L : ℝ≥0), LipschitzWith L W ∧ ∀ x, ‖x‖ ≤ A → W x = V x := by
  lift K to ℝ≥0 using hK
  rcases lt_or_ge 0 A with hA | hA
  · have hball (x : E) : ‖(A / max A ‖x‖) • x‖ ≤ A := by
      have hx : 0 < max A ‖x‖ := hA.trans_le (le_max_left _ _)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hx]
      gcongr
      exact le_max_right _ _
    refine ⟨fun x => V ((A / max A ‖x‖) • x), K * 2,
      LipschitzWith.of_dist_le_mul fun x y => ?_, fun x hx => ?_⟩
    · simp only [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
      exact (hV _ _ (hball x) (hball y)).trans
        (mul_le_mul_of_nonneg_left (norm_smul_sub_smul_le_two_mul hA x y) K.coe_nonneg)
    · simp only [max_eq_left hx, div_self hA.ne', one_smul]
  · exact ⟨fun _ => V 0, 0, LipschitzWith.const _, fun x hx => by
      rw [norm_le_zero_iff.1 (hx.trans hA)]⟩

omit [NormedSpace ℝ E] in
/-- A map that is Lipschitz on every ball is locally Lipschitz. -/
private theorem locallyLipschitz_of_forall_ball {F : Type*} [SeminormedAddCommGroup F] {V : E → F}
    (hV : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A → ‖V x - V y‖ ≤ K * ‖x - y‖) :
    LocallyLipschitz V := fun x => by
  obtain ⟨K, hK, h⟩ := hV (‖x‖ + 1)
  lift K to ℝ≥0 using hK
  refine ⟨K, ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds (by simp),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  simpa only [dist_eq_norm] using h y z (mem_ball_zero_iff.1 hy).le (mem_ball_zero_iff.1 hz).le

/-- **Forward uniqueness of solutions.** Let `V` be Lipschitz on every ball. Two solutions of
`x' = V x` that are continuous on `[0, ∞)`, solve the equation for `t > 0` and have the same value
at `0` agree on `[0, ∞)`. -/
theorem forwardFlow_unique (V : E → E)
    (hV_lip : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A → ‖V x - V y‖ ≤ K * ‖x - y‖)
    {f g : ℝ → E} (hfc : ContinuousOn f (Ici 0)) (hf : ∀ t, 0 < t → HasDerivAt f (V (f t)) t)
    (hgc : ContinuousOn g (Ici 0)) (hg : ∀ t, 0 < t → HasDerivAt g (V (g t)) t)
    (h0 : f 0 = g 0) : EqOn f g (Ici 0) :=
  (locallyLipschitz_of_forall_ball hV_lip).locallyLipschitzOn
    |>.eqOn_of_isPreconnected_of_hasDerivAt_interior (S := univ) isPreconnected_Ici self_mem_Ici hfc
      (fun t ht => hf t (by simpa using ht)) (mapsTo_univ _ _) hgc
      (fun t ht => hg t (by simpa using ht)) (mapsTo_univ _ _) h0

variable [CompleteSpace E]

/-- **Solutions for bounded times and starting points.** Let `V` be Lipschitz on every ball, and
suppose that every solution of `x' = V x` on `[0, s]`, `s ≤ T`, that starts in the ball of radius
`r` ends in the ball of radius `ρ`. Then there is a field `W`, Lipschitz on the whole space, whose
global solutions that start in the ball of radius `r` solve the equation of `V` up to time `T`. -/
theorem exists_globalSolution_forall_eq {V : E → E}
    (hV_lip : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A → ‖V x - V y‖ ≤ K * ‖x - y‖)
    {T r ρ : ℝ} (hρ : ∀ (θ : ℝ → E) (s : ℝ), 0 ≤ s → s ≤ T → ‖θ 0‖ ≤ r →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt θ (V (θ t)) (Icc 0 s) t) → ‖θ s‖ ≤ ρ) :
    ∃ (W : E → E) (L : ℝ≥0) (hW : LipschitzWith L W), ∀ x, ‖x‖ ≤ r → ∀ t ∈ Icc 0 T,
      W (ODE.globalSolution W hW x t) = V (ODE.globalSolution W hW x t) := by
  obtain ⟨K, hK, hVK⟩ := hV_lip (max ρ r + 1)
  obtain ⟨W, L, hW, hWV⟩ := exists_lipschitzWith_eq_on_ball hK hVK
  refine ⟨W, L, hW, fun x hx t ht => hWV _ ?_⟩
  -- the solution never reaches the radius `max ρ r + 1` inside which the two fields agree
  refine (le_of_forall_bootstrap (r := max ρ r + 1) (C := max ρ r)
    (ODE.continuous_globalSolution_apply W hW x).norm.continuousOn (lt_add_one _) (ht.1.trans ht.2)
    ?_ (fun s hs hb => ?_) t ht).trans (lt_add_one _).le
  · rw [ODE.globalSolution_zero]
    linarith [le_max_right ρ r]
  · refine (hρ _ s hs.1 hs.2 (by rwa [ODE.globalSolution_zero]) fun u hu => ?_).trans
      (le_max_left _ _)
    rw [← hWV _ (hb u hu)]
    exact (ODE.hasDerivAt_globalSolution W hW x u).hasDerivWithinAt

omit [CompleteSpace E] in
/-- **Gluing of solutions for bounded times.** Suppose that for every `k` the function `α k` is
continuous and, for starting points and times at most `k`, solves `x' = V x`. Then there is a
continuous flow for all starting points and all positive times. -/
private theorem exists_flow_of_forall_nat {V : E → E} (hV : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A → ‖V x - V y‖ ≤ K * ‖x - y‖)
    {α : ℕ → E → ℝ → E} (h0 : ∀ k x, α k x 0 = x)
    (hc : ∀ k, Continuous fun q : E × ℝ => α k q.1 q.2)
    (hα : ∀ (k : ℕ) (x : E), ‖x‖ ≤ k → ∀ t ∈ Icc (0 : ℝ) k, HasDerivAt (α k x) (V (α k x t)) t) :
    ∃ Φ : E → ℝ → E, (∀ x, Φ x 0 = x) ∧ (∀ x t, 0 < t → HasDerivAt (Φ x) (V (Φ x t)) t) ∧
      Continuous fun p : E × ℝ => Φ p.1 p.2 := by
  -- the pieces agree where both solve the equation
  have hagree (k l : ℕ) (x : E) (hk : ‖x‖ ≤ k) (hl : ‖x‖ ≤ l) (t : ℝ) (ht : 0 ≤ t) (htk : t ≤ k)
      (htl : t ≤ l) : α k x t = α l x t := by
    have hcx (j : ℕ) : ContinuousOn (α j x) (Icc 0 t) :=
      ((hc j).comp (by fun_prop : Continuous fun s : ℝ => (x, s))).continuousOn
    refine (locallyLipschitz_of_forall_ball hV).locallyLipschitzOn
      |>.eqOn_of_isPreconnected_of_hasDerivAt_interior (S := univ) isPreconnected_Icc
        (left_mem_Icc.2 ht) (hcx k) (fun s hs => ?_) (mapsTo_univ _ _) (hcx l) (fun s hs => ?_)
        (mapsTo_univ _ _) (by rw [h0, h0]) (right_mem_Icc.2 ht)
    all_goals rw [interior_Icc] at hs
    · exact hα k x hk s ⟨hs.1.le, hs.2.le.trans htk⟩
    · exact hα l x hl s ⟨hs.1.le, hs.2.le.trans htl⟩
  -- the piece is chosen from the point; negative times are sent to `0`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : E → ℝ → E, ∀ (x : E) (t : ℝ) (k : ℕ), ‖x‖ ≤ k → t ≤ k →
      Φ x t = α k x (max t 0) := by
    refine ⟨fun x t => α ⌈max ‖x‖ t⌉₊ x (max t 0), fun x t k hx ht => ?_⟩
    have hle := Nat.le_ceil (max ‖x‖ t)
    exact hagree _ k x ((le_max_left _ _).trans hle) hx _ (le_max_right _ _)
      (max_le ((le_max_right _ _).trans hle) (Nat.cast_nonneg _)) (max_le ht (Nat.cast_nonneg _))
  refine ⟨Φ, fun x => ?_, fun x t ht => ?_, continuous_iff_continuousAt.2 fun p => ?_⟩
  · rw [hΦ x 0 _ (Nat.le_ceil _) (Nat.cast_nonneg _), max_self, h0]
  · obtain ⟨k, hk⟩ := exists_nat_gt (max ‖x‖ t)
    obtain ⟨hx, htk⟩ := max_lt_iff.1 hk
    rw [hΦ x t k hx.le htk.le, max_eq_left ht.le]
    refine (hα k x hx.le t ⟨ht.le, htk.le⟩).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht htk] with s hs
    rw [hΦ x s k hx.le hs.2.le, max_eq_left hs.1.le]
  · obtain ⟨k, hk⟩ := exists_nat_gt (max ‖p.1‖ p.2)
    obtain ⟨hx, htk⟩ := max_lt_iff.1 hk
    refine ((hc k).comp (by fun_prop : Continuous fun q : E × ℝ =>
      (q.1, max q.2 0))).continuousAt.congr ?_
    filter_upwards [(isOpen_ball.prod isOpen_Iio).mem_nhds
      ⟨mem_ball_zero_iff.2 hx, mem_Iio.2 htk⟩] with q hq
    exact (hΦ q.1 q.2 k (mem_ball_zero_iff.1 hq.1).le (mem_Iio.1 hq.2).le).symm

/-- **Forward flow from a priori bounds.** Let `V` be Lipschitz on every ball, and suppose that
solutions on `[0, S]` that start in a ball stay in a ball whose radius depends only on the starting
radius and on a bound for `S`. Then there is a map `Φ : E → ℝ → E`, continuous in both variables,
such that `Φ x` solves `x' = V x` for all positive times and `Φ x 0 = x`. For negative times the
values carry no meaning. By `forwardFlow_unique` the values at positive times are determined. -/
theorem exists_forward_flow (V : E → E)
    (hV_lip : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A → ‖V x - V y‖ ≤ K * ‖x - y‖)
    (hprior : ∀ T r : ℝ, ∃ ρ : ℝ, ∀ (θ : ℝ → E) (S : ℝ), 0 ≤ S → S ≤ T →
      ‖θ 0‖ ≤ r → (∀ t ∈ Icc 0 S, HasDerivWithinAt θ (V (θ t)) (Icc 0 S) t) → ‖θ S‖ ≤ ρ) :
    ∃ Φ : E → ℝ → E, (∀ x, Φ x 0 = x) ∧ (∀ x t, 0 < t → HasDerivAt (Φ x) (V (Φ x t)) t) ∧
      Continuous (fun p : E × ℝ => Φ p.1 p.2) := by
  choose ρ hρ using hprior
  choose W L hW hWV using fun k : ℕ => exists_globalSolution_forall_eq hV_lip (hρ k k)
  refine exists_flow_of_forall_nat hV_lip (α := fun k => ODE.globalSolution (W k) (hW k))
    (fun k x => ODE.globalSolution_zero _ _ x)
    (fun k => (ODE.continuous_globalSolution (W k) (hW k)).comp continuous_swap)
    fun k x hx t ht => ?_
  rw [← hWV k x hx t ht]
  exact ODE.hasDerivAt_globalSolution (W k) (hW k) x t
