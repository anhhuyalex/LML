/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Moments.Basic

/-!
# Uniform approximation for convex functionals below the log-Laplace transform

Let `Φ` be a convex functional on a vector space of functions on a measure space, with
`∫ g ≤ Φ g ≤ log ∫ exp g`. Free energies have this form: they are convex in the energy, the lower
bound is Jensen's inequality, and the upper bound is the annealed bound. Convexity turns the two
bounds into a modulus of continuity that does not depend on `Φ`, although `Φ` need not have a
derivative that is given by a bounded density.

## Main declarations

* `ProbabilityTheory.sub_le_mul_log_integral_exp_sub_integral`: the extrapolation inequality.
* `ProbabilityTheory.tendstoUniformly_of_convexOn_of_tendsto_ae`: if `g n → f` almost everywhere
  with an exponentially integrable bound, then `Φ i (g n) → Φ i f` uniformly in `i`.
* `ProbabilityTheory.measurableExpMoments`: the vector space of the measurable functions all of
  whose exponential moments are finite.
* `ProbabilityTheory.eventually_forall_abs_sub_lt_of_convexOn_measurableExpMoments`: the
  approximation theorem on this space.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The extrapolation inequality** for a convex functional `Φ` with `∫ g ≤ Φ g ≤ log ∫ exp g`:
the function `f` is the convex combination `(1 - s) g + s h` with `h = g + s⁻¹ (f - g)`, so
`Φ f - Φ g ≤ s (Φ h - Φ g) ≤ s (log ∫ exp h - ∫ g)`. -/
theorem sub_le_mul_log_integral_exp_sub_integral {V : Submodule ℝ (Ω → ℝ)} {Φ : (Ω → ℝ) → ℝ}
    (hΦ : ConvexOn ℝ (V : Set (Ω → ℝ)) Φ) (hl : ∀ g ∈ V, ∫ ω, g ω ∂μ ≤ Φ g)
    (hu : ∀ g ∈ V, Φ g ≤ Real.log (∫ ω, Real.exp (g ω) ∂μ)) {f g : Ω → ℝ} (hf : f ∈ V)
    (hg : g ∈ V) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    Φ f - Φ g ≤ s * (Real.log (∫ ω, Real.exp (g ω + s⁻¹ * (f ω - g ω)) ∂μ) - ∫ ω, g ω ∂μ) := by
  set h : Ω → ℝ := fun ω => g ω + s⁻¹ * (f ω - g ω)
  have hh : h ∈ V := V.add_mem hg (V.smul_mem s⁻¹ (V.sub_mem hf hg))
  have e : f = (1 - s) • g + s • h := by
    ext ω
    have := hs.1.ne'
    simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have h1 := hΦ.2 hg hh (sub_nonneg.2 hs.2) hs.1.le (by ring)
  rw [← e, smul_eq_mul, smul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (hu h hh) hs.1.le
  have h3 := mul_le_mul_of_nonneg_left (hl g hg) hs.1.le
  linarith

/-- The extrapolation from `a` through `a'` with the factor `r` is at most `(1 + 2 r) b` when `a`
and `a'` are at most `b` in absolute value. -/
private theorem abs_add_mul_sub_le {a a' b r : ℝ} (hr : 0 ≤ r) (ha : |a| ≤ b) (ha' : |a'| ≤ b) :
    |a + r * (a' - a)| ≤ (1 + 2 * r) * b := by
  calc |a + r * (a' - a)| ≤ |a| + r * (|a'| + |a|) := by
        refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
        rw [abs_mul, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) hr
    _ ≤ b + r * (b + b) := by gcongr
    _ = _ := by ring

/-- If `u n` and `v n` converge to `f` almost everywhere and are bounded in absolute value by `B`,
where `exp (t * B)` is integrable for every `t`, then the log-Laplace transforms of the
extrapolations `u n + r (v n - u n)` converge to the one of `f`. -/
private theorem tendsto_log_integral_exp_extrapolation {u v : ℕ → Ω → ℝ} {f B : Ω → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hum : ∀ n, AEStronglyMeasurable (u n) μ)
    (hvm : ∀ n, AEStronglyMeasurable (v n) μ) (huB : ∀ n, ∀ᵐ ω ∂μ, |u n ω| ≤ B ω)
    (hvB : ∀ n, ∀ᵐ ω ∂μ, |v n ω| ≤ B ω) (hB : ∀ t, Integrable (fun ω => Real.exp (t * B ω)) μ)
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun n => u n ω) atTop (𝓝 (f ω)))
    (hv : ∀ᵐ ω ∂μ, Tendsto (fun n => v n ω) atTop (𝓝 (f ω)))
    (hf : ∫ ω, Real.exp (f ω) ∂μ ≠ 0) :
    Tendsto (fun n => Real.log (∫ ω, Real.exp (u n ω + r * (v n ω - u n ω)) ∂μ)) atTop
      (𝓝 (Real.log (∫ ω, Real.exp (f ω) ∂μ))) := by
  refine (Real.continuousAt_log hf).tendsto.comp (tendsto_integral_of_dominated_convergence _
    (fun n => Real.continuous_exp.comp_aestronglyMeasurable
      ((hum n).add (((hvm n).sub (hum n)).const_mul r))) (hB (1 + 2 * r)) (fun n => ?_) ?_)
  · filter_upwards [huB n, hvB n] with ω h h'
    simpa only [Real.norm_eq_abs, Real.abs_exp] using
      Real.exp_le_exp.2 (le_of_abs_le (abs_add_mul_sub_le hr h h'))
  · filter_upwards [hu, hv] with ω h h'
    exact (Real.continuous_exp.tendsto _).comp (by simpa using h.add ((h'.sub h).const_mul r))

/-- **Uniform approximation for convex functionals between the mean and the log-Laplace
transform.** Let `Φ i` be convex functionals on a vector space `V` of functions, with
`∫ g ≤ Φ i g ≤ log ∫ exp g`. If the functions `g n` in `V` converge almost everywhere to `f` in `V`
and `|g n| ≤ B`, where `exp (t * B)` is integrable for every `t`, then `Φ i (g n) → Φ i f` uniformly
in `i`. No bound of the `Φ i` in terms of a density is needed. -/
theorem tendstoUniformly_of_convexOn_of_tendsto_ae {V : Submodule ℝ (Ω → ℝ)}
    {Φ : ι → (Ω → ℝ) → ℝ} (hΦ : ∀ i, ConvexOn ℝ (V : Set (Ω → ℝ)) (Φ i))
    (hl : ∀ i, ∀ g ∈ V, ∫ ω, g ω ∂μ ≤ Φ i g)
    (hu : ∀ i, ∀ g ∈ V, Φ i g ≤ Real.log (∫ ω, Real.exp (g ω) ∂μ)) {f : Ω → ℝ} {g : ℕ → Ω → ℝ}
    (hf : f ∈ V) (hg : ∀ n, g n ∈ V) (hgm : ∀ n, AEStronglyMeasurable (g n) μ) {B : Ω → ℝ}
    (hgB : ∀ n, ∀ᵐ ω ∂μ, |g n ω| ≤ B ω) (hB : ∀ t, Integrable (fun ω => Real.exp (t * B ω)) μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 (f ω))) :
    TendstoUniformly (fun n i => Φ i (g n)) (fun i => Φ i f) atTop := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · have h0 : ∀ i, ∀ g ∈ V, Φ i g = 0 := fun i g hg =>
      le_antisymm (by simpa using hu i g hg) (by simpa using hl i g hg)
    simp only [h0 _ _ hf, h0 _ _ (hg _)]
    exact Metric.tendstoUniformly_iff.2 fun ε hε => .of_forall fun _ _ => by simpa using hε
  have : NeZero μ := ⟨hμ⟩
  have hfm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_tendsto_ae _ hgm hlim
  have hfB : ∀ᵐ ω ∂μ, |f ω| ≤ B ω := by
    filter_upwards [hlim, ae_all_iff.2 hgB] with ω h1 h2
    exact le_of_tendsto' h1.abs h2
  have hfe : Integrable (fun ω => Real.exp (f ω)) μ := (hB 1).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable hfm) (hfB.mono fun ω h => by
      simpa using le_of_abs_le h)
  have hfe0 := (integral_exp_pos hfe).ne'
  set J := Real.log (∫ ω, Real.exp (f ω) ∂μ) - ∫ ω, f ω ∂μ
  have hmean : Tendsto (fun n => ∫ ω, g n ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ hgm (hB 1) (fun n => (hgB n).mono fun ω h => by
      simpa using h.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) hlim
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  have hJ : 0 < |J| + 1 := by positivity
  obtain ⟨s, hs, hsε⟩ : ∃ s ∈ Set.Ioc (0 : ℝ) 1, s * (|J| + 1) < ε :=
    ⟨min 1 (ε / (2 * (|J| + 1))), ⟨by positivity, min_le_left _ _⟩, by
      calc min 1 (ε / (2 * (|J| + 1))) * (|J| + 1) ≤ ε / (2 * (|J| + 1)) * (|J| + 1) := by
            gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε⟩
  have hs0 := inv_pos.2 hs.1
  -- the bracket of the extrapolation inequality converges to `J` in both directions
  have hJlt : J < |J| + 1 := (le_abs_self J).trans_lt (lt_add_one _)
  have h1 := (tendsto_log_integral_exp_extrapolation (v := fun _ => f) hs0.le hgm (fun _ => hfm) hgB
    (fun _ => hfB) hB hlim (ae_of_all _ fun _ => tendsto_const_nhds) hfe0).sub hmean
  have h2 := (tendsto_log_integral_exp_extrapolation (u := fun _ => f) hs0.le (fun _ => hfm) hgm
    (fun _ => hfB) hgB hB (ae_of_all _ fun _ => tendsto_const_nhds) hlim hfe0).sub_const
      (∫ ω, f ω ∂μ)
  filter_upwards [h1.eventually_lt_const hJlt, h2.eventually_lt_const hJlt] with n hn1 hn2 i
  have e1 := sub_le_mul_log_integral_exp_sub_integral (hΦ i) (hl i) (hu i) hf (hg n) hs
  have e2 := sub_le_mul_log_integral_exp_sub_integral (hΦ i) (hl i) (hu i) (hg n) hf hs
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨(e1.trans (mul_le_mul_of_nonneg_left hn1.le hs.1.le)).trans_lt hsε,
    (e2.trans (mul_le_mul_of_nonneg_left hn2.le hs.1.le)).trans_lt hsε⟩

/-- The measurable functions `u` such that `exp (t * |u|)` is integrable for every `t`. They form a
vector space, which is the natural domain of free energies as functions of the energy. -/
def measurableExpMoments (μ : Measure Ω) [IsFiniteMeasure μ] : Submodule ℝ (Ω → ℝ) where
  carrier := {u | Measurable u ∧ ∀ t : ℝ, Integrable (fun ω => Real.exp (t * |u ω|)) μ}
  add_mem' := fun {u v} ⟨hu, hui⟩ ⟨hv, hvi⟩ => by
    refine ⟨hu.add hv, fun t => ((hui (2 * |t|)).add (hvi (2 * |t|))).mono'
      (measurable_norm.comp (hu.add hv) |>.const_mul t).exp.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)⟩
    simp only [Pi.add_apply, Real.norm_eq_abs, Real.abs_exp]
    have h1 : t * |u ω + v ω| ≤ |t| * (|u ω| + |v ω|) :=
      (mul_le_mul_of_nonneg_right (le_abs_self t) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg t))
    rcases le_total |u ω| |v ω| with h | h
    · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (h1.trans ?_))
      calc |t| * (|u ω| + |v ω|) ≤ |t| * (|v ω| + |v ω|) := by gcongr
        _ = 2 * |t| * |v ω| := by ring
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 (h1.trans ?_)) (Real.exp_pos _).le
      calc |t| * (|u ω| + |v ω|) ≤ |t| * (|u ω| + |u ω|) := by gcongr
        _ = 2 * |t| * |u ω| := by ring
  zero_mem' := ⟨measurable_const, fun t => by simp⟩
  smul_mem' := fun c u ⟨hu, hui⟩ => ⟨hu.const_mul c, fun t => by
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc] using hui (t * |c|)⟩

section MeasurableExpMoments

variable [IsFiniteMeasure μ] {u : Ω → ℝ}

theorem mem_measurableExpMoments : u ∈ measurableExpMoments μ ↔
    Measurable u ∧ ∀ t : ℝ, Integrable (fun ω => Real.exp (t * |u ω|)) μ := Iff.rfl

/-- A measurable function with a dominating function all of whose exponential moments are finite. -/
theorem mem_measurableExpMoments_of_abs_le (hu : Measurable u) {B : Ω → ℝ}
    (hB : ∀ t, Integrable (fun ω => Real.exp (t * B ω)) μ) (h : ∀ᵐ ω ∂μ, |u ω| ≤ B ω) :
    u ∈ measurableExpMoments μ :=
  ⟨hu, fun t => (hB |t|).mono' ((measurable_norm.comp hu).const_mul t).exp.aestronglyMeasurable
    (h.mono fun ω hω => by
      simp only [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self t) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hω (abs_nonneg t))))⟩

theorem integrable_exp_abs_of_mem_measurableExpMoments (h : u ∈ measurableExpMoments μ) :
    Integrable (fun ω => Real.exp |u ω|) μ := by
  simpa only [one_mul] using h.2 1

theorem integrable_exp_of_mem_measurableExpMoments (h : u ∈ measurableExpMoments μ) :
    Integrable (fun ω => Real.exp (u ω)) μ :=
  (integrable_exp_abs_of_mem_measurableExpMoments h).mono' h.1.exp.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa using le_abs_self (u ω))

theorem integrable_of_mem_measurableExpMoments (h : u ∈ measurableExpMoments μ) :
    Integrable u μ :=
  (integrable_exp_abs_of_mem_measurableExpMoments h).mono' h.1.aestronglyMeasurable
    (ae_of_all _ fun ω => (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |u ω|))

/-- **Uniform approximation for convex functionals between the mean and the log-Laplace transform**,
on the space of the measurable functions with exponential moments. If `g n → f` almost everywhere
and `|g n| ≤ B`, where `exp (t * B)` is integrable for every `t`, then `Φ i (g n) → Φ i f` uniformly
in `i`. -/
theorem eventually_forall_abs_sub_lt_of_convexOn_measurableExpMoments {Φ : ι → (Ω → ℝ) → ℝ}
    (hΦ : ∀ i, ConvexOn ℝ (measurableExpMoments μ : Set (Ω → ℝ)) (Φ i))
    (hl : ∀ i, ∀ g ∈ measurableExpMoments μ, ∫ ω, g ω ∂μ ≤ Φ i g)
    (hu : ∀ i, ∀ g ∈ measurableExpMoments μ, Φ i g ≤ Real.log (∫ ω, Real.exp (g ω) ∂μ))
    {f : Ω → ℝ} {g : ℕ → Ω → ℝ} (hf : Measurable f) (hg : ∀ n, Measurable (g n)) {B : Ω → ℝ}
    (hgB : ∀ n, ∀ᵐ ω ∂μ, |g n ω| ≤ B ω) (hB : ∀ t, Integrable (fun ω => Real.exp (t * B ω)) μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 (f ω))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, |Φ i (g n) - Φ i f| < ε := by
  have hfB : ∀ᵐ ω ∂μ, |f ω| ≤ B ω := by
    filter_upwards [hlim, ae_all_iff.2 hgB] with ω h1 h2
    exact le_of_tendsto' h1.abs h2
  have h := tendstoUniformly_of_convexOn_of_tendsto_ae hΦ hl hu
    (mem_measurableExpMoments_of_abs_le hf hB hfB)
    (fun n => mem_measurableExpMoments_of_abs_le (hg n) hB (hgB n))
    (fun n => (hg n).aestronglyMeasurable) hgB hB hlim
  filter_upwards [Metric.tendstoUniformly_iff.1 h ε hε] with n hn i
  simpa only [Real.dist_eq, abs_sub_comm] using hn i

end MeasurableExpMoments

end ProbabilityTheory
