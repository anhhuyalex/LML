/-
Copyright (c) 2027 Anh H. Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh H. Nguyen
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Laplace's method for concave exponents that converge

For concave exponents `f i` converging locally uniformly to `F` with a strict maximum at `x₀`, and
`a i → ∞`, the tilted measures `μ.tilted (a i * f i)` concentrate at `x₀`. Concavity turns a gap on
a sphere into a linear decay outside it, so no tail assumption is needed.

## Main results

* `ConcaveOn.sub_le_of_sphere`: a concave function which drops by `δ` on the sphere of radius `r`
  drops by `δ t / r` at distance `t ≥ r`.
* `MeasureTheory.tendsto_integral_tilted_mul_of_concaveOn`: concentration of the tilted measures.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A concave function which drops by at least `δ ≥ 0` on the sphere of radius `r` around `x₀`
drops by at least `δ ‖x - x₀‖ / r` outside the sphere. -/
theorem ConcaveOn.sub_le_of_sphere {f : E → ℝ} (hf : ConcaveOn ℝ univ f) {x₀ x : E} {r δ : ℝ}
    (hr : 0 < r) (hs : ∀ y ∈ sphere x₀ r, f y ≤ f x₀ - δ) (hx : r ≤ ‖x - x₀‖) :
    f x ≤ f x₀ - δ * ‖x - x₀‖ / r := by
  set t := ‖x - x₀‖ with ht
  have ht0 : 0 < t := hr.trans_le hx
  set y := (1 - r / t) • x₀ + (r / t) • x with hy
  have hmem : y ∈ sphere x₀ r := by
    have e1 : y - x₀ = (r / t) • (x - x₀) := by rw [hy]; module
    rw [mem_sphere_iff_norm, e1, norm_smul, Real.norm_of_nonneg (by positivity), ← ht,
      div_mul_cancel₀ _ ht0.ne']
  have hrt : 0 ≤ 1 - r / t := sub_nonneg.2 ((div_le_one ht0).2 hx)
  have h := hf.2 (mem_univ x₀) (mem_univ x) hrt (div_nonneg hr.le ht0.le) (sub_add_cancel 1 _)
  rw [← hy, smul_eq_mul, smul_eq_mul] at h
  have h2 := h.trans (hs y hmem)
  have h3 : (r / t) * (f x - f x₀) ≤ -δ := by linear_combination h2
  have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg ht0.le hr.le)
  rw [← mul_assoc, div_mul_div_cancel₀ hr.ne', div_self ht0.ne', one_mul] at h4
  have e2 : t / r * -δ = -(δ * t / r) := by ring
  linarith

namespace MeasureTheory

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- `exp (-‖x - x₀‖)` is integrable for a Haar measure. -/
theorem integrable_exp_neg_norm_sub (x₀ : E) :
    Integrable (fun x => Real.exp (-‖x - x₀‖)) μ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Module.finrank ℝ E + 1 := ⟨_, rfl⟩
  have hlt : Module.finrank ℝ E < n := by omega
  have h := integrable_one_add_norm (μ := μ) (E := E) (r := n) (Nat.cast_lt.2 hlt)
  refine ((Integrable.comp_sub_right h x₀).const_mul (n.factorial * Real.exp 1)).mono'
    (by fun_prop) (.of_forall fun x => ?_)
  have ht : (0 : ℝ) ≤ 1 + ‖x - x₀‖ := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ ht n
  rw [div_le_iff₀ (by positivity), add_comm (1 : ℝ), Real.exp_add] at h1
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), add_comm (1 : ℝ), Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h1.trans_eq (by ring)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {g : E → G}

/-- A tilted average is close to `g₀` if the weighted error is dominated by `ε w + T` and the
normalisation is not too small. -/
private lemma norm_integral_tilted_sub_le_of_integrals {f : E → ℝ} {x₀ : E} (hg : Continuous g)
    {ε ρ a δ K : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hwi : Integrable (fun x => Real.exp (a * f x)) μ)
    (herr : Integrable (fun x => Real.exp (a * f x) * ‖g x - g x₀‖) μ)
    (hTi : Integrable (fun x => K * Real.exp (-(a * δ)) * Real.exp (-‖x - x₀‖)) μ)
    (hdom : ∀ x, Real.exp (a * f x) * ‖g x - g x₀‖ ≤
      ε * Real.exp (a * f x) + K * Real.exp (-(a * δ)) * Real.exp (-‖x - x₀‖))
    (hZ : μ.real (ball x₀ ρ) * Real.exp (-(a * (δ / 2))) ≤ ∫ x, Real.exp (a * f x) ∂μ) :
    ‖∫ x, g x ∂(μ.tilted fun x => a * f x) - g x₀‖ ≤
      ε + K * (∫ x, Real.exp (-‖x - x₀‖) ∂μ) / μ.real (ball x₀ ρ) *
        Real.exp (-(a * (δ / 2))) := by
  set Z := ∫ x, Real.exp (a * f x) ∂μ with hZdef
  have hV0 : 0 < μ.real (ball x₀ ρ) :=
    ENNReal.toReal_pos (measure_ball_pos μ x₀ hρ).ne' measure_ball_lt_top.ne
  have hZ0 : 0 < Z := (mul_pos hV0 (Real.exp_pos _)).trans_le hZ
  have hgi : Integrable (fun x => Real.exp (a * f x) • (g x - g x₀)) μ := by
    refine herr.mono' ((hwi.aestronglyMeasurable.smul
      (hg.sub continuous_const).aestronglyMeasurable)) (.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have e1 : ∫ x, g x ∂(μ.tilted fun x => a * f x) - g x₀ =
      Z⁻¹ • ∫ x, Real.exp (a * f x) • (g x - g x₀) ∂μ := by
    have h2 : (fun x => Real.exp (a * f x) • g x) =
        fun x => Real.exp (a * f x) • (g x - g x₀) + Real.exp (a * f x) • g x₀ := by
      funext x
      rw [← smul_add, sub_add_cancel]
    rw [integral_tilted]
    simp only [div_eq_inv_mul, ← smul_smul, ← hZdef]
    rw [integral_smul, h2, integral_add hgi (hwi.smul_const _), integral_smul_const, ← hZdef,
      smul_add, smul_smul, inv_mul_cancel₀ hZ0.ne', one_smul, add_sub_cancel_right]
  have h3 : ‖∫ x, Real.exp (a * f x) • (g x - g x₀) ∂μ‖ ≤
      ε * Z + K * Real.exp (-(a * δ)) * ∫ x, Real.exp (-‖x - x₀‖) ∂μ := by
    refine (norm_integral_le_of_norm_le ((hwi.const_mul ε).add hTi) (.of_forall fun x => ?_)).trans
      (le_of_eq ?_)
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hdom x
    · simp only [Pi.add_apply]
      rw [integral_add (hwi.const_mul ε) hTi, integral_const_mul, integral_const_mul]
  rw [e1, norm_smul, norm_inv, Real.norm_of_nonneg hZ0.le, inv_mul_le_iff₀ hZ0]
  refine h3.trans ?_
  rw [mul_add, mul_comm ε]
  refine add_le_add le_rfl ?_
  set I := ∫ x, Real.exp (-‖x - x₀‖) ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => Real.exp_nonneg _
  have e2 : Real.exp (-(a * δ)) = Real.exp (-(a * (δ / 2))) * Real.exp (-(a * (δ / 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc K * Real.exp (-(a * δ)) * I
      = (μ.real (ball x₀ ρ) * Real.exp (-(a * (δ / 2)))) *
          (K * I / μ.real (ball x₀ ρ) * Real.exp (-(a * (δ / 2)))) := by
        rw [e2]
        field_simp
    _ ≤ Z * (K * I / μ.real (ball x₀ ρ) * Real.exp (-(a * (δ / 2)))) :=
        mul_le_mul_of_nonneg_right hZ (by positivity)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ G] [CompleteSpace G] in
/-- Outside the ball the weighted error of an exponent with linear decay decays exponentially. -/
private lemma exp_mul_norm_sub_le_of_linear_decay {f : E → ℝ} {x x₀ : E} {r δ C c a : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hC : 0 ≤ C) (hc : 0 ≤ c) (ha0 : 0 ≤ a)
    (ha : 2 * (c + 1) * r / δ ≤ a) (hout : f x ≤ -(δ * ‖x - x₀‖ / r)) (hx : r ≤ ‖x - x₀‖)
    (hgb : ∀ x, ‖g x‖ ≤ C * Real.exp (c * ‖x - x₀‖)) :
    Real.exp (a * f x) * ‖g x - g x₀‖ ≤
      2 * C * Real.exp (-(a * (δ / 2))) * Real.exp (-‖x - x₀‖) := by
  set t := ‖x - x₀‖ with ht
  have h1 : ‖g x - g x₀‖ ≤ 2 * C * Real.exp (c * t) := by
    have h0 : ‖g x₀‖ ≤ C * Real.exp (c * t) := by
      refine (hgb x₀).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      rw [sub_self, norm_zero, mul_zero]
      positivity
    exact (norm_sub_le _ _).trans (by linarith [hgb x])
  have h2 : Real.exp (a * f x) ≤ Real.exp (-(a * (δ * t / r))) := by
    refine Real.exp_le_exp.2 ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left hout ha0
  refine (mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
  have h3 : 2 * (c + 1) ≤ a * δ / r := by
    rw [le_div_iff₀ hr]
    exact (div_le_iff₀ hδ).1 ha
  have h4 : -(a * (δ * t / r)) + c * t ≤ -(a * (δ / 2)) + -t := by
    have e1 : a * (δ * t / r) = a * δ / r * t := by ring
    have e2 : a * (δ / 2) = a * δ / r * r / 2 := by field_simp
    rw [e1, e2]
    have h5 : 0 ≤ a * δ / r := le_trans (by positivity) h3
    nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg (x - x₀)),
      mul_le_mul_of_nonneg_left hx h5]
  calc Real.exp (-(a * (δ * t / r))) * (2 * C * Real.exp (c * t))
      = 2 * C * Real.exp (-(a * (δ * t / r)) + c * t) := by rw [Real.exp_add]; ring
    _ ≤ 2 * C * Real.exp (-(a * (δ / 2)) + -t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-- The weight of a continuous exponent with linear decay is integrable. -/
private lemma integrable_exp_mul_of_linear_decay {f : E → ℝ} {x₀ : E} (hf : Continuous f)
    {r δ c a : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hc : 0 ≤ c) (ha0 : 0 ≤ a)
    (ha : 2 * (c + 1) * r / δ ≤ a) (hout : ∀ x, r ≤ ‖x - x₀‖ → f x ≤ -(δ * ‖x - x₀‖ / r)) :
    Integrable (fun x => Real.exp (a * f x)) μ := by
  have hwc : Continuous fun x => Real.exp (a * f x) := by fun_prop
  refine Integrable.mono' ((integrable_exp_neg_norm_sub (μ := μ) x₀).add
    ((hwc.continuousOn.integrableOn_compact (μ := μ)
      (isCompact_closedBall x₀ r)).integrable_indicator measurableSet_closedBall))
    hwc.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Pi.add_apply]
  rcases le_or_gt ‖x - x₀‖ r with h | h
  · rw [Set.indicator_of_mem (mem_closedBall_iff_norm.2 h)]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)
  · refine le_add_of_le_of_nonneg ?_ (Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _)
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (hout x h.le) ha0).trans ?_)
    have h1 : 1 ≤ a * δ / r := by
      rw [one_le_div hr]
      have h2 := (div_le_iff₀ hδ).1 ha
      nlinarith [mul_nonneg hc hr.le]
    have e1 : a * -(δ * ‖x - x₀‖ / r) = -(a * δ / r * ‖x - x₀‖) := by ring
    rw [e1, neg_le_neg_iff]
    exact le_mul_of_one_le_left (norm_nonneg _) h1

/-- The quantitative form of Laplace's method for an exponent with linear decay. -/
private lemma norm_integral_tilted_sub_le {f : E → ℝ} {x₀ : E} (hf : Continuous f)
    (hg : Continuous g) {ε r ρ δ C c a : ℝ} (hε : 0 < ε) (hr : 0 < r) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hc : 0 ≤ c) (ha0 : 0 ≤ a) (ha : 2 * (c + 1) * r / δ ≤ a)
    (hout : ∀ x, r ≤ ‖x - x₀‖ → f x ≤ -(δ * ‖x - x₀‖ / r))
    (hin : ∀ x ∈ ball x₀ ρ, -(δ / 4) ≤ f x)
    (hgb : ∀ x, ‖g x‖ ≤ C * Real.exp (c * ‖x - x₀‖)) (hgr : ∀ x ∈ ball x₀ r, ‖g x - g x₀‖ ≤ ε) :
    ‖∫ x, g x ∂(μ.tilted fun x => a * f x) - g x₀‖ ≤
      ε + 2 * C * (∫ x, Real.exp (-‖x - x₀‖) ∂μ) / μ.real (ball x₀ ρ) *
        Real.exp (-(a * (δ / 4))) := by
  set w : E → ℝ := fun x => Real.exp (a * f x) with hw
  have hwc : Continuous w := by fun_prop
  set T : E → ℝ := fun x => 2 * C * Real.exp (-(a * (δ / 2))) * Real.exp (-‖x - x₀‖) with hT
  have hTi : Integrable T μ := (integrable_exp_neg_norm_sub x₀).const_mul _
  have hdom (x : E) (hx : r ≤ ‖x - x₀‖) : w x * ‖g x - g x₀‖ ≤ T x :=
    exp_mul_norm_sub_le_of_linear_decay hr hδ hC hc ha0 ha (hout x hx) hx hgb
  have hwi : Integrable w μ := integrable_exp_mul_of_linear_decay hf hr hδ hc ha0 ha hout
  have herr : Integrable (fun x => w x * ‖g x - g x₀‖) μ := by
    refine Integrable.mono' ((hwi.const_mul ε).add hTi) (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
    rcases lt_or_ge ‖x - x₀‖ r with h | h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hgr x (mem_ball_iff_norm.2 h)) (Real.exp_nonneg _)
    · exact le_add_of_nonneg_of_le (mul_nonneg hε.le (Real.exp_nonneg _)) (hdom x h)
  have hZ : μ.real (ball x₀ ρ) * Real.exp (-(a * (δ / 2 / 2))) ≤ ∫ x, w x ∂μ := by
    have h1 := setIntegral_ge_of_const_le_real (μ := μ) (f := w)
      (c := Real.exp (-(a * (δ / 2 / 2)))) measurableSet_ball measure_ball_lt_top.ne
      (fun x hx => Real.exp_le_exp.2 (by
        rw [← mul_neg]
        refine mul_le_mul_of_nonneg_left ((le_of_eq (by ring)).trans (hin x hx)) ha0))
      hwi.integrableOn
    rw [mul_comm]
    exact h1.trans (setIntegral_le_integral hwi (.of_forall fun x => Real.exp_nonneg _))
  rw [show δ / 4 = δ / 2 / 2 by ring]
  exact norm_integral_tilted_sub_le_of_integrals hg hρ (by positivity) hwi herr hTi (fun x => by
    rcases lt_or_ge ‖x - x₀‖ r with h | h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hgr x (mem_ball_iff_norm.2 h)) (Real.exp_nonneg _)
    · exact le_add_of_nonneg_of_le (mul_nonneg hε.le (Real.exp_nonneg _)) (hdom x h)) hZ

omit [MeasurableSpace E] [BorelSpace E] in
/-- Eventually the concave exponents peak near `x₀`: outside the sphere they decay linearly, and on
a small ball they are almost as large as at the centre. -/
private lemma eventually_gap_of_tendstoLocallyUniformly {ι : Type*} {l : Filter ι}
    {f : ι → E → ℝ} {F : E → ℝ} {x₀ : E} (hf : ∀ i, ConcaveOn ℝ univ (f i))
    (hlim : TendstoLocallyUniformly f F l) (hF : Continuous F) (hmax : ∀ x ≠ x₀, F x < F x₀)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∃ ρ > 0, ∀ᶠ i in l,
      (∀ x, r ≤ ‖x - x₀‖ → f i x - f i x₀ ≤ -(δ * ‖x - x₀‖ / r)) ∧
      ∀ x ∈ ball x₀ ρ, -(δ / 4) ≤ f i x - f i x₀ := by
  have hS : IsCompact (sphere x₀ r) := isCompact_sphere x₀ r
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ y ∈ sphere x₀ r, m ≤ F x₀ - F y := by
    refine hS.exists_forall_le' (continuous_const.sub hF).continuousOn fun y hy => ?_
    refine sub_pos.2 (hmax y fun h => ?_)
    rw [h, mem_sphere_iff_norm, sub_self, norm_zero] at hy
    exact hr.ne hy
  obtain ⟨ρ, hρ, hρF⟩ := Metric.continuousAt_iff.1 hF.continuousAt (m / 32) (by positivity)
  refine ⟨m / 2, by positivity, min ρ r, lt_min hρ hr, ?_⟩
  have hun := (tendstoLocallyUniformly_iff_forall_isCompact.1 hlim) _ (isCompact_closedBall x₀ r)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hun (m / 32) (by positivity)] with i hi
  have hclose (y : E) (hy : y ∈ closedBall x₀ r) : |F y - f i y| < m / 32 := hi y hy
  have h0 := abs_lt.1 (hclose x₀ (mem_closedBall_self hr.le))
  constructor
  · intro x hx
    have h := (hf i).sub_le_of_sphere (x₀ := x₀) (δ := m / 2) hr (fun y hy => by
      have h1 := abs_lt.1 (hclose y (sphere_subset_closedBall hy))
      have h2 := hmle y hy
      linarith [h0.1, h0.2, h1.1, h1.2]) hx
    linarith
  · intro x hx
    have hxr : x ∈ closedBall x₀ r :=
      ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hx)
    have h1 := abs_lt.1 (hclose x hxr)
    have h2 := hρF (x := x) (mem_ball.1 (ball_subset_ball (min_le_left _ _) hx))
    rw [Real.dist_eq, abs_lt] at h2
    linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- **Laplace's method for concave exponents that converge.** Let `f i` be concave, converging
locally uniformly to `F`, continuous with a strict maximum at `x₀`, let `a i → ∞`, and let `g` be
continuous with at most exponential growth. Then `∫ g d(μ.tilted (a i * f i)) → g x₀`. -/
theorem tendsto_integral_tilted_mul_of_concaveOn {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    {f : ι → E → ℝ} {F : E → ℝ} {x₀ : E} (ha : Tendsto a l atTop)
    (hf : ∀ i, ConcaveOn ℝ univ (f i)) (hlim : TendstoLocallyUniformly f F l) (hF : Continuous F)
    (hmax : ∀ x ≠ x₀, F x < F x₀) (hg : Continuous g) {C c : ℝ} (hc : 0 ≤ c)
    (hgb : ∀ x, ‖g x‖ ≤ C * Real.exp (c * ‖x - x₀‖)) :
    Tendsto (fun i => ∫ x, g x ∂(μ.tilted fun x => a i * f i x)) l (𝓝 (g x₀)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r, hr, hgr⟩ := Metric.continuousAt_iff.1 hg.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, ρ, hρ, hev⟩ :=
    eventually_gap_of_tendstoLocallyUniformly hf hlim hF hmax (half_pos hr)
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hgb x₀)) (Real.exp_pos _)
  set V := μ.real (ball x₀ ρ) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ x₀ hρ).ne' measure_ball_lt_top.ne
  set I := ∫ x, Real.exp (-‖x - x₀‖) ∂μ with hI
  have hsmall : Tendsto (fun i => 2 * C * I / V * Real.exp (-(a i * (δ / 4)))) l (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (ha.atTop_mul_const (by positivity : (0
        : ℝ) < δ / 4))
    simpa only [mul_zero, Function.comp_def] using h.const_mul (2 * C * I / V)
  filter_upwards [hev, ha.eventually_ge_atTop (2 * (c + 1) * (r / 2) / δ), ha.eventually_ge_atTop 0,
    hsmall.eventually_lt_const (half_pos hε)] with i hi hai ha0 hsm
  have h := norm_integral_tilted_sub_le (μ := μ) (x₀ := x₀) (g := g) (f := fun x => f i x - f i x₀)
    ?_ hg (half_pos hε) (half_pos hr) hρ hδ hC hc ha0 hai hi.1 hi.2 hgb fun x hx =>
      by
        rw [← dist_eq_norm]
        exact (hgr (x := x) ((mem_ball.1 hx).trans (half_lt_self hr))).le
  · have e1 : (μ.tilted fun x => a i * f i x) = μ.tilted fun x => a i * (f i x - f i x₀) := by
      have h2 : (fun x => a i * (f i x - f i x₀)) = fun x => a i * f i x + -(a i * f i x₀) := by
        funext x
        ring
      rw [h2, Measure.tilted_add_const]
    rw [e1, dist_eq_norm]
    exact h.trans_lt (by linarith)
  · have := (hf i).locallyLipschitz.continuous
    fun_prop

end MeasureTheory
