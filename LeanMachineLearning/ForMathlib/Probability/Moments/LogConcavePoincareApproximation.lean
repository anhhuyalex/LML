/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcavePoincare

/-!
# The Brascamp--Lieb bound for locally Lipschitz functions

Cutting off a bounded truncation gives bounded global Lipschitz approximants. Dominated
convergence controls their squared descending slopes, and lower semicontinuity of extended
variance gives the bound for the original function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology

local notation "slope(" f ", " x ")" =>
  limsup (fun y => max (f x - f y) 0 / ‖y - x‖) (𝓝 x)

/-- The descending slope at a differentiability point is bounded by the norm of the derivative. -/
theorem HasFDerivAt.limsup_max_sub_div_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {L : E →L[ℝ] ℝ} {x : E} (hd : HasFDerivAt f L x) :
    slope(f, x) ≤ ‖L‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : IsCoboundedUnder (· ≤ ·) (𝓝 x) (fun y => max (f x - f y) 0 / ‖y - x‖) :=
    IsCoboundedUnder.of_frequently_ge
      (Eventually.of_forall fun _ => div_nonneg (le_max_right _ _) (norm_nonneg _)).frequently
  apply limsup_le_of_le hc
  filter_upwards [hd.isLittleO.def hε] with y hy
  refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) (max_le ?_ (by positivity))
  calc
    f x - f y ≤ ‖f y - f x‖ := by
      rw [norm_sub_rev, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ ‖f y - f x - L (y - x)‖ + ‖L (y - x)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f y - f x - L (y - x)) (L (y - x))
    _ ≤ ε * ‖y - x‖ + ‖L‖ * ‖y - x‖ :=
      add_le_add hy (L.le_opNorm _)
    _ = _ := by ring

private theorem locallyLipschitz_of_eventually_nnnorm_fderiv_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : Differentiable ℝ f)
    (hbound : ∀ x : E, ∃ K : ℝ≥0, ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y‖₊ ≤ K) :
    LocallyLipschitz f := by
  intro x
  obtain ⟨K, hK⟩ := hbound x
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp hK
  refine ⟨K, ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  exact (convex_ball x r).lipschitzOnWith_of_nnnorm_fderiv_le (fun y _ => hf y)
    (fun _ hy => hrK hy)

namespace MeasureTheory

private theorem LipschitzOnWith.lipschitzWith_of_eq_const_off_closedBall
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} {a : α} {b : β} {r : ℝ} {K B : ℝ≥0}
    (hK : LipschitzOnWith K f (closedBall a (r + 1)))
    (hB : ∀ x, dist (f x) b ≤ B) (hconst : ∀ x ∉ closedBall a r, f x = b) :
    LipschitzWith (max K B) f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hout {x y : α} (hy : y ∉ closedBall a (r + 1)) :
      dist (f x) (f y) ≤ (max K B : ℝ≥0) * dist x y := by
    have hy' : y ∉ closedBall a r := fun h => hy (closedBall_subset_closedBall (by linarith) h)
    rw [hconst y hy']
    by_cases hx : x ∈ closedBall a r
    · have hd : 1 ≤ dist x y := by
        rw [mem_closedBall] at hx
        have hh := lt_of_not_ge (fun h => hy (mem_closedBall.mpr h))
        linarith [dist_triangle y x a, dist_comm y x]
      calc
        _ ≤ (B : ℝ) := hB x
        _ ≤ (B : ℝ) * dist x y := le_mul_of_one_le_right B.coe_nonneg hd
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right K B) dist_nonneg
    · rw [hconst x hx, dist_self]
      exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  by_cases hy : y ∈ closedBall a (r + 1)
  · by_cases hx : x ∈ closedBall a (r + 1)
    · exact (hK.dist_le_mul _ hx _ hy).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K B) dist_nonneg)
    · rw [dist_comm (f x), dist_comm x]
      exact hout hx
  · exact hout hy

local notation "cutoff(" R ", " x ")" => max 0 (min 1 (R + 1 - ‖x‖))
local notation "truncate(" M ", " f ", " x ")" => max (-M) (min M (f x))

private theorem lipschitzWith_cutoff {E : Type*} [NormedAddCommGroup E] (R : ℝ) :
    LipschitzWith 1 (fun x : E => cutoff(R, x)) := by
  apply LipschitzWith.const_max
  apply LipschitzWith.const_min
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul,
    show R + 1 - ‖x‖ - (R + 1 - ‖y‖) = ‖y‖ - ‖x‖ by ring]
  rw [abs_sub_comm, dist_eq_norm]
  exact abs_norm_sub_norm_le _ _

private theorem exists_lipschitzWith_cutoff_mul
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {g : E → ℝ}
    (hg : LocallyLipschitz g) (R : ℝ) {M : ℝ≥0} (hgM : ∀ x, |g x| ≤ M) :
    ∃ K, LipschitzWith K (fun x => cutoff(R, x) * g x) := by
  let φ : E → ℝ := fun x => cutoff(R, x)
  let s := closedBall (0 : E) (R + 1 + 1)
  have hφ := lipschitzWith_cutoff (E := E) R
  have hφ₀ (x : E) : 0 ≤ φ x := le_max_left _ _
  have hφ₁ (x : E) : φ x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall _ _) (hg.locallyLipschitzOn (s := s))
  have hprod : LipschitzOnWith (K + M) (fun x => φ x * g x) s := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have hg := hK.dist_le_mul _ hx _ hy
    have hφxy := hφ.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hg hφxy
    simp only [Real.dist_eq, NNReal.coe_add]
    rw [show φ x * g x - φ y * g y = φ x * (g x - g y) + (φ x - φ y) * g y by ring]
    calc
      _ ≤ |φ x * (g x - g y)| + |(φ x - φ y) * g y| := abs_add_le _ _
      _ ≤ (K : ℝ) * dist x y + dist x y * (M : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hφ₀ x)]
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hφ₁ x)).trans hg)
          (mul_le_mul hφxy (hgM y) (abs_nonneg _) dist_nonneg)
      _ = _ := by ring
  refine ⟨_, LipschitzOnWith.lipschitzWith_of_eq_const_off_closedBall hprod (b := (0 : ℝ))
    (B := M) ?_ ?_⟩
  · intro x
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (hφ₀ x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hφ₁ x)).trans (hgM x)
  · intro x hx
    have h : R + 1 ≤ ‖x‖ := by
      exact le_of_not_ge (fun hh => hx (by simpa [Metric.mem_closedBall, dist_zero_right] using hh))
    simp [min_eq_right (by linarith : R + 1 - ‖x‖ ≤ 1), max_eq_left (sub_nonpos.mpr h)]

section Slope
variable {E : Type*} [NormedAddCommGroup E] {f g : E → ℝ}

local notation "decQuot(" f ", " x ", " y ")" => max (f x - f y) 0 / ‖y - x‖

private theorem decQuot_nonneg (f : E → ℝ) (x y : E) :
    0 ≤ decQuot(f, x, y) := div_nonneg (le_max_right _ _) (norm_nonneg _)

private theorem isBoundedUnder_le_decQuot (hf : LocallyLipschitz f) (x : E) :
    IsBoundedUnder (· ≤ ·) (𝓝 x) (fun y => decQuot(f, x, y)) := by
  obtain ⟨K, s, hs, hK⟩ := hf x
  apply isBoundedUnder_of_eventually_le (a := (K : ℝ))
  filter_upwards [hs] with y hy
  have hd := hK.dist_le_mul x (mem_of_mem_nhds hs) y hy
  rw [show dist x y = ‖y - x‖ by rw [dist_comm, dist_eq_norm], Real.dist_eq] at hd
  exact div_le_of_le_mul₀ (norm_nonneg _) K.coe_nonneg
    (max_le ((le_abs_self _).trans hd) (mul_nonneg K.coe_nonneg (norm_nonneg _)))

/-- The descending slope is nonnegative wherever the function is locally Lipschitz. -/
theorem _root_.LocallyLipschitz.limsup_max_sub_div_norm_nonneg (hf : LocallyLipschitz f) (x : E) :
    0 ≤ slope(f, x) :=
  le_limsup_of_frequently_le (Eventually.of_forall (decQuot_nonneg f x)).frequently
    (isBoundedUnder_le_decQuot hf x)

private theorem slope_le_add_of_decQuot_le {x : E} {B : ℝ} (hf : LocallyLipschitz f)
    (h : ∀ᶠ y in 𝓝 x, decQuot(g, x, y) ≤ decQuot(f, x, y) + B) :
    slope(g, x) ≤ slope(f, x) + B := by
  have hfco : IsCoboundedUnder (· ≤ ·) (𝓝 x) (fun y => decQuot(f, x, y)) :=
    IsCoboundedUnder.of_frequently_ge (Eventually.of_forall (decQuot_nonneg f x)).frequently
  have hgco : IsCoboundedUnder (· ≤ ·) (𝓝 x) (fun y => decQuot(g, x, y)) :=
    IsCoboundedUnder.of_frequently_ge (Eventually.of_forall (decQuot_nonneg g x)).frequently
  have hfb := isBoundedUnder_le_decQuot hf x
  rw [← limsup_add_const (𝓝 x) (fun y => decQuot(f, x, y)) B hfb hfco]
  exact limsup_le_limsup h hgco (isBoundedUnder_le_add hfb isBoundedUnder_const)

private theorem slope_congr_of_eventuallyEq {x : E} (h : f =ᶠ[𝓝 x] g) :
    slope(f, x) = slope(g, x) := by
  have hx := h.eq_of_nhds
  apply limsup_congr
  filter_upwards [h] with y hy using by rw [hx, hy]

private theorem max_sub_zero_le_of_monotone_of_lipschitzWith {F : ℝ → ℝ} (hF : Monotone F)
    (hL : LipschitzWith 1 F) (x y : ℝ) :
    max (F x - F y) 0 ≤ max (x - y) 0 := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right (sub_nonpos.mpr (hF hxy))]
    exact le_max_right _ _
  · rw [max_eq_left (sub_nonneg.mpr (hF hyx)), max_eq_left (sub_nonneg.mpr hyx)]
    have h := hL.dist_le_mul x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul,
      abs_of_nonneg (sub_nonneg.mpr (hF hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)] using h

private theorem slope_truncate_le (hf : LocallyLipschitz f) (M : ℝ) (x : E) :
    slope((fun y => truncate(M, f, y)), x) ≤ slope(f, x) := by
  let F (t : ℝ) := max (-M) (min M t)
  have hm : Monotone F := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
  have hL : LipschitzWith 1 F := (LipschitzWith.id.const_min _).const_max _
  simpa only [add_zero] using slope_le_add_of_decQuot_le (x := x) (B := 0)
    (g := fun y => F (f y)) hf (Eventually.of_forall fun y => by
      rw [add_zero]
      exact div_le_div_of_nonneg_right (max_sub_zero_le_of_monotone_of_lipschitzWith hm hL _ _)
        (norm_nonneg _))

private theorem slope_mul_le_add {φ : E → ℝ} (hφ : LipschitzWith 1 φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1) (hf : LocallyLipschitz f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) (x : E) :
    slope((fun y => φ y * f y), x) ≤ slope(f, x) + B := by
  have hB₀ : 0 ≤ B := (abs_nonneg (f x)).trans (hB x)
  refine slope_le_add_of_decQuot_le (g := fun y : E => φ y * f y) (x := x)
    (B := B) hf (Eventually.of_forall fun y => ?_)
  by_cases hxy : y = x
  · simp [hxy, hB₀]
  have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hφd := hφ.dist_le_mul x y
  rw [show dist x y = ‖y - x‖ by rw [dist_comm, dist_eq_norm],
    Real.dist_eq, NNReal.coe_one, one_mul] at hφd
  have h1 : φ x * (f x - f y) ≤ max (f x - f y) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (hφ₀ x)).trans
      (mul_le_of_le_one_left (le_max_right _ _) (hφ₁ x))
  have h2 : (φ x - φ y) * f y ≤ B * ‖y - x‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm B]
    exact mul_le_mul hφd (hB y) (abs_nonneg _) hnorm.le
  have hsub : φ x * f x - φ y * f y = φ x * (f x - f y) + (φ x - φ y) * f y := by
    ring
  have hmax : max (φ x * f x - φ y * f y) 0 ≤ max (f x - f y) 0 + B * ‖y - x‖ := by
    rw [hsub]
    exact max_le (add_le_add h1 h2) (add_nonneg (le_max_right _ _) (mul_nonneg hB₀ hnorm.le))
  change max (φ x * f x - φ y * f y) 0 / ‖y - x‖ ≤ max (f x - f y) 0 / ‖y - x‖ + B
  apply (div_le_iff₀ hnorm).mpr
  rw [add_mul, div_mul_cancel₀ _ hnorm.ne']
  exact hmax

end Slope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure]
  {C : Set E} {H : E → ℝ} {κ : ℝ}

private theorem eventually_cutoff_mul_eq {E : Type*} [NormedAddCommGroup E]
    (g : ℕ → E → ℝ) (x : E) :
    ∀ᶠ n : ℕ in atTop, (fun y => cutoff((n : ℝ), y) * g n y) =ᶠ[𝓝 x] g n := by
  filter_upwards [eventually_ge_atTop (⌈‖x‖ + 1⌉₊)] with n hn
  have hxn : ‖x‖ + 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < 1 by norm_num)] with y hy
  have hy' : ‖y‖ ≤ (n : ℝ) := by
    have hh := norm_le_norm_add_norm_sub x y
    rw [norm_sub_rev x y] at hh
    rw [Metric.mem_ball, dist_eq_norm] at hy
    linarith only [hh, hy, hxn]
  have hφ : cutoff((n : ℝ), y) = 1 := by
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  change cutoff((n : ℝ), y) * g n y = g n y
  rw [hφ, one_mul]

private theorem eventually_truncate_eq {E : Type*} [TopologicalSpace E] {f : E → ℝ} {x : E}
    (hf : ContinuousAt f x) :
    ∀ᶠ n : ℕ in atTop, (fun y => truncate((n : ℝ), f, y)) =ᶠ[𝓝 x] f := by
  filter_upwards [eventually_ge_atTop (⌈|f x| + 1⌉₊)] with n hn
  have hxn : |f x| + 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  filter_upwards [hf.abs.eventually_lt continuousAt_const (lt_add_one _)] with y hy
  have hb : |f y| ≤ (n : ℝ) := hy.le.trans hxn
  change max (-(n : ℝ)) (min n (f y)) = f y
  rw [min_eq_right ((le_abs_self _).trans hb), max_eq_right (neg_le_of_abs_le hb)]

private theorem tendsto_integral_slope_sq_of_cutoff_mul
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {G : Measure E} [IsFiniteMeasure G]
    {f g : E → ℝ} (hg : LocallyLipschitz g) {M : ℝ} (hgM : ∀ x, |g x| ≤ M)
    (hslope : ∀ x, slope(g, x) ≤ slope(f, x))
    (hs : Integrable (fun x => slope(f, x) ^ 2) G) :
    let F (n : ℕ) (x : E) := cutoff((n : ℝ), x) * g x
    (∀ n, LocallyLipschitz (F n)) →
    (∀ n, AEStronglyMeasurable (fun x => slope(F n, x) ^ 2) G) →
    Tendsto (fun n => ∫ x, slope(F n, x) ^ 2 ∂G) atTop
      (𝓝 (∫ x, slope(g, x) ^ 2 ∂G)) := by
  intro F hF hFmeas
  have heq (x : E) : ∀ᶠ n : ℕ in atTop, F n =ᶠ[𝓝 x] g := eventually_cutoff_mul_eq (fun _ => g) x
  have hφ₀ (n : ℕ) (x : E) : 0 ≤ cutoff((n : ℝ), x) := le_max_left _ _
  have hφ₁ (n : ℕ) (x : E) : cutoff((n : ℝ), x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hslopeLim (x : E) : Tendsto (fun n => slope(F n, x) ^ 2) atTop (𝓝 (slope(g, x) ^ 2)) :=
    tendsto_const_nhds.congr' ((heq x).mono fun _ hn => congrArg (fun z : ℝ => z ^ 2)
      (slope_congr_of_eventuallyEq hn).symm)
  have hSqBound (n : ℕ) (x : E) : ‖slope(F n, x) ^ 2‖ ≤
      2 * slope(f, x) ^ 2 + 2 * M ^ 2 := by
    have hK := hF n
    have hb := slope_mul_le_add (lipschitzWith_cutoff (E := E) (n : ℝ)) (hφ₀ n)
      (hφ₁ n) hg hgM x
    have hle : slope(F n, x) ≤ slope(f, x) + M := hb.trans (add_le_add (hslope x) le_rfl)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (hK.limsup_max_sub_div_norm_nonneg x) hle 2).trans
      (by nlinarith [sq_nonneg (slope(f, x) - M)])
  exact tendsto_integral_of_dominated_convergence (μ := G)
    (fun x => 2 * slope(f, x) ^ 2 + 2 * M ^ 2)
    hFmeas
    ((hs.const_mul 2).add (integrable_const _))
    (fun n => ae_of_all _ (hSqBound n)) (ae_of_all _ hslopeLim)

private theorem evariance_le_integral_limsup_sq_of_midpoint_gap_truncate
    (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {f : E → ℝ} (hf : LocallyLipschitz f)
    (hs : Integrable (fun x => slope(f, x) ^ 2) ((μ₀.restrict C).tilted fun x => -H x))
    (M : ℝ≥0) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    evariance (fun x => truncate((M : ℝ), f, x)) G ≤
      ENNReal.ofReal ((2 * κ)⁻¹ * ∫ x, slope(f, x) ^ 2 ∂G) := by
  let G := (μ₀.restrict C).tilted fun x => -H x
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted_restrict hC0 hZ
  let g : E → ℝ := fun x => truncate((M : ℝ), f, x)
  let F (n : ℕ) (x : E) := cutoff((n : ℝ), x) * g x
  have hg : LocallyLipschitz g := (hf.const_min _).const_max _
  have hgM (x : E) : |g x| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self M.coe_nonneg) (min_le_left _ _)⟩
  have hφ₀ (n : ℕ) (x : E) : 0 ≤ cutoff((n : ℝ), x) := le_max_left _ _
  have hφ₁ (n : ℕ) (x : E) : cutoff((n : ℝ), x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hFM (n : ℕ) (x : E) : ‖F n x‖ ≤ M := by
    rw [Real.norm_eq_abs, show F n x = cutoff((n : ℝ), x) * g x from rfl,
      abs_mul, abs_of_nonneg (hφ₀ n x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hφ₁ n x)).trans (hgM x)
  have hFn (n : ℕ) : ∃ K, LipschitzWith K (F n) := exists_lipschitzWith_cutoff_mul hg _ hgM
  have hFmeas (n : ℕ) : Measurable (F n) := by
    obtain ⟨K, hK⟩ := hFn n
    exact hK.continuous.measurable
  have heq (x : E) : ∀ᶠ n : ℕ in atTop, F n =ᶠ[𝓝 x] g := eventually_cutoff_mul_eq (fun _ => g) x
  have hFlim (x : E) : Tendsto (fun n => F n x) atTop (𝓝 (g x)) :=
    tendsto_const_nhds.congr' ((heq x).mono fun _ hn => hn.eq_of_nhds.symm)
  have hbound (n : ℕ) : Integrable (fun x => slope(F n, x) ^ 2) G ∧
      Var[F n; G] ≤ (2 * κ)⁻¹ * ∫ x, slope(F n, x) ^ 2 ∂G := by
    obtain ⟨K, hK⟩ := hFn n
    exact variance_le_integral_limsup_sq_of_midpoint_gap hC hCm hZ hC0 hmid hκ hK
      (ae_of_all _ (hFM n))
  have hSfin := tendsto_integral_slope_sq_of_cutoff_mul hg hgM
    (slope_truncate_le hf (M : ℝ)) hs (fun n => by
      obtain ⟨K, hK⟩ := hFn n
      exact hK.locallyLipschitz) (fun n => (hbound n).1.aestronglyMeasurable)
  have hlim : Tendsto (fun n => ENNReal.ofReal ((2 * κ)⁻¹ * ∫ x, slope(F n, x) ^ 2 ∂G)) atTop
      (𝓝 (ENNReal.ofReal ((2 * κ)⁻¹ * ∫ x, slope(g, x) ^ 2 ∂G))) :=
    ENNReal.tendsto_ofReal (hSfin.const_mul (2 * κ)⁻¹)
  have he (n : ℕ) : evariance (F n) G ≤
      ENNReal.ofReal ((2 * κ)⁻¹ * ∫ x, slope(F n, x) ^ 2 ∂G) := by
    have hm : MemLp (F n) 2 G :=
      MemLp.of_bound (hFmeas n).aestronglyMeasurable _ (ae_of_all _ (hFM n))
    rw [← hm.ofReal_variance_eq]
    exact ENNReal.ofReal_le_ofReal (hbound n).2
  have hgl : evariance g G ≤ ENNReal.ofReal ((2 * κ)⁻¹ * ∫ x, slope(g, x) ^ 2 ∂G) := by
    calc
      _ ≤ liminf (fun n => evariance (F n) G) atTop :=
        evariance_le_liminf_of_ae_tendsto (fun n => (hFmeas n).aemeasurable) (ae_of_all _ hFlim)
      _ ≤ liminf (fun n => ENNReal.ofReal ((2 * κ)⁻¹ * ∫ x, slope(F n, x) ^ 2 ∂G)) atTop :=
        liminf_le_liminf (Eventually.of_forall he)
      _ = _ := hlim.liminf_eq
  refine hgl.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hs ?_
  exact ae_of_all _ fun x =>
    pow_le_pow_left₀ (hg.limsup_max_sub_div_norm_nonneg x) (slope_truncate_le hf _ x) 2

/-- **Brascamp--Lieb Poincaré inequality** for a locally Lipschitz function with square-integrable
descending slope (Talagrand, Vol. I, (3.157)). -/
theorem memLp_and_variance_le_integral_limsup_sq_of_midpoint_gap
    (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {f : E → ℝ} (hf : LocallyLipschitz f)
    (hs : Integrable (fun x => slope(f, x) ^ 2) ((μ₀.restrict C).tilted fun x => -H x)) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    MemLp f 2 G ∧ Var[f; G] ≤ (2 * κ)⁻¹ * ∫ x, slope(f, x) ^ 2 ∂G := by
  let G := (μ₀.restrict C).tilted fun x => -H x
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted_restrict hC0 hZ
  let g (n : ℕ) (x : E) := truncate((n : ℝ), f, x)
  have hgm (n : ℕ) : AEMeasurable (g n) G :=
    (measurable_const.max (measurable_const.min hf.continuous.measurable)).aemeasurable
  have hlim (x : E) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    exact (eventually_truncate_eq hf.continuous.continuousAt).mono
      fun _ he => he.eq_of_nhds.symm
  let B := (2 * κ)⁻¹ * ∫ x, slope(f, x) ^ 2 ∂G
  have hb (n : ℕ) : evariance (g n) G ≤ ENNReal.ofReal B :=
    evariance_le_integral_limsup_sq_of_midpoint_gap_truncate hC hCm hZ hC0 hmid hκ hf hs n
  have h := (evariance_le_liminf_of_ae_tendsto hgm (ae_of_all _ hlim)).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently)
  have hin : MemLp f 2 G :=
    not_not.mp ((evariance_eq_top_iff hf.continuous.measurable.aestronglyMeasurable).not.mp
      (h.trans_lt ENNReal.ofReal_lt_top).ne)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  exact ⟨hin, by simpa only [variance, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h⟩

private theorem exists_seq_lipschitzWith_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {f : E → ℝ} (hf : LocallyLipschitz f) :
    ∃ F : ℕ → E → ℝ, (∀ n, ∃ K, LipschitzWith K (F n)) ∧
      ∀ x, ∀ᶠ n in atTop, F n =ᶠ[𝓝 x] f := by
  let g (n : ℕ) (x : E) := truncate((n : ℝ), f, x)
  let F (n : ℕ) (x : E) := cutoff((n : ℝ), x) * g n x
  have hFn (n : ℕ) : ∃ K, LipschitzWith K (F n) := by
    have hgn : LocallyLipschitz (g n) := (hf.const_min _).const_max _
    have hn (x : E) : |g n x| ≤ (n : ℝ≥0) :=
      abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_left _ _)⟩
    exact exists_lipschitzWith_cutoff_mul hgn _ hn
  refine ⟨F, hFn, fun x => ?_⟩
  filter_upwards [eventually_cutoff_mul_eq g x, eventually_truncate_eq hf.continuous.continuousAt]
    with n h1 h2
  exact h1.trans h2

private theorem measurable_slope_of_locallyLipschitz
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {f : E → ℝ} (hf : LocallyLipschitz f) :
    Measurable (fun x => slope(f, x)) := by
  obtain ⟨F, hFn, hEq⟩ := exists_seq_lipschitzWith_eventuallyEq hf
  apply measurable_of_tendsto_metrizable
    (f := fun n x => slope(F n, x)) (fun n => by
      obtain ⟨K, hK⟩ := hFn n
      exact hK.measurable_limsup_max_sub_div_norm)
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_const_nhds.congr'
  exact (hEq x).mono fun _ h => (slope_congr_of_eventuallyEq h).symm

private theorem ae_differentiableAt_of_locallyLipschitz {f : E → ℝ}
    (hf : LocallyLipschitz f) : ∀ᵐ x ∂μ₀, DifferentiableAt ℝ f x := by
  obtain ⟨F, hFn, hEq⟩ := exists_seq_lipschitzWith_eventuallyEq hf
  have hD (n : ℕ) : ∀ᵐ x ∂μ₀, DifferentiableAt ℝ (F n) x := by
    obtain ⟨K, hK⟩ := hFn n
    exact hK.ae_differentiableAt
  filter_upwards [ae_all_iff.mpr hD] with x hx
  obtain ⟨n, heq⟩ := (hEq x).exists
  exact heq.differentiableAt_iff.mp (hx n)

/-- **Brascamp--Lieb Poincaré inequality** in terms of the derivative norm for a locally
Lipschitz function with square-integrable derivative (Talagrand, Vol. I, (3.157)). -/
theorem memLp_and_variance_le_integral_norm_fderiv_sq_of_locallyLipschitz_of_midpoint_gap
    (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {f : E → ℝ} (hf : LocallyLipschitz f)
    (hi : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) ((μ₀.restrict C).tilted fun x => -H x)) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    MemLp f 2 G ∧ Var[f; G] ≤ (2 * κ)⁻¹ * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂G := by
  let G := (μ₀.restrict C).tilted fun x => -H x
  have hm : Measurable (fun x => slope(f, x) ^ 2) :=
    (measurable_slope_of_locallyLipschitz hf).pow_const 2
  have hD : ∀ᵐ x ∂G, DifferentiableAt ℝ f x :=
    (tilted_absolutelyContinuous _ _).ae_le
      (ae_mono Measure.restrict_le_self (ae_differentiableAt_of_locallyLipschitz hf))
  have hle : ∀ᵐ x ∂G, slope(f, x) ^ 2 ≤ ‖fderiv ℝ f x‖ ^ 2 :=
    hD.mono fun x hx =>
      pow_le_pow_left₀ (hf.limsup_max_sub_div_norm_nonneg x)
        hx.hasFDerivAt.limsup_max_sub_div_norm_le 2
  have hs : Integrable (fun x => slope(f, x) ^ 2) G := hi.mono' hm.aestronglyMeasurable
    (hle.mono fun _ hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hx)
  obtain ⟨hfL, hv⟩ := memLp_and_variance_le_integral_limsup_sq_of_midpoint_gap
    hC hCm hZ hC0 hmid hκ hf hs
  exact ⟨hfL, hv.trans (mul_le_mul_of_nonneg_left
    (integral_mono_ae hs hi hle) (by positivity))⟩

/-- The derivative-norm bound for an everywhere differentiable function whose derivative is
locally bounded and square integrable. -/
theorem memLp_and_variance_le_integral_norm_fderiv_sq_of_midpoint_gap
    (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {f : E → ℝ} (hf : Differentiable ℝ f)
    (hbound : ∀ x : E, ∃ K : ℝ≥0, ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y‖₊ ≤ K)
    (hi : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) ((μ₀.restrict C).tilted fun x => -H x)) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    MemLp f 2 G ∧ Var[f; G] ≤ (2 * κ)⁻¹ * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂G :=
  memLp_and_variance_le_integral_norm_fderiv_sq_of_locallyLipschitz_of_midpoint_gap hC hCm hZ hC0
    hmid hκ (locallyLipschitz_of_eventually_nnnorm_fderiv_le hf hbound) hi

/-- **Brascamp--Lieb Poincaré inequality** for a function Lipschitz on the convex support of a
tilted law. Its values away from the support may be arbitrary. -/
theorem memLp_and_variance_le_integral_limsup_sq_of_lipschitzOnWith_of_midpoint_gap
    (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith A f C) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    MemLp f 2 G ∧ Integrable (fun x => slope(f, x) ^ 2) G ∧
      Var[f; G] ≤ (2 * κ)⁻¹ * ∫ x, slope(f, x) ^ 2 ∂G := by
  let G := (μ₀.restrict C).tilted fun x => -H x
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted_restrict hC0 hZ
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have hac : G ≪ μ₀.restrict C := tilted_absolutelyContinuous _ _
  have hfront : μ₀ (frontier C) = 0 := hC.addHaar_frontier μ₀
  have hI : ∀ᵐ x ∂G, x ∈ interior C := by
    have hnull : ∀ᵐ x ∂μ₀, x ∉ frontier C :=
      ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hfront)
    have hF : ∀ᵐ x ∂μ₀.restrict C, x ∉ frontier C := ae_mono Measure.restrict_le_self hnull
    filter_upwards [ae_mem_of_tilted_restrict (μ₀ := μ₀) (H := H) hCm, hac.ae_le hF]
      with x hx hxf
    by_contra hxu
    exact hxf ⟨subset_closure hx, hxu⟩
  have heq : f =ᵐ[G] g := hI.mono fun _ hx => hfg (interior_subset hx)
  have hseq : (fun x => slope(f, x) ^ 2) =ᵐ[G] fun x => slope(g, x) ^ 2 := by
    filter_upwards [hI] with x hx
    have hN : ∀ᶠ y in 𝓝 x, y ∈ C := mem_interior_iff_mem_nhds.mp hx
    have hnear : f =ᶠ[𝓝 x] g := hN.mono fun _ hy => hfg hy
    rw [slope_congr_of_eventuallyEq hnear]
  have hs : Integrable (fun x => slope(g, x) ^ 2) G :=
    hg.integrable_limsup_max_sub_div_norm_sq
  obtain ⟨hgL, hgv⟩ := memLp_and_variance_le_integral_limsup_sq_of_midpoint_gap
    hC hCm hZ hC0 hmid hκ hg.locallyLipschitz hs
  refine ⟨hgL.ae_eq heq.symm, hs.congr hseq.symm, ?_⟩
  rw [variance_congr heq, integral_congr_ae hseq]
  exact hgv

/-- The Brascamp--Lieb Poincaré bound under `2 * κ`-strong convexity. -/
theorem memLp_and_variance_le_integral_limsup_sq_of_strongConvexOn
    (hH : StrongConvexOn C (2 * κ) H) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hκ : 0 < κ) {f : E → ℝ} (hf : LocallyLipschitz f)
    (hs : Integrable (fun x => slope(f, x) ^ 2) ((μ₀.restrict C).tilted fun x => -H x)) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    MemLp f 2 G ∧ Var[f; G] ≤ (2 * κ)⁻¹ * ∫ x, slope(f, x) ^ 2 ∂G :=
  memLp_and_variance_le_integral_limsup_sq_of_midpoint_gap hH.1 hCm hZ hC0
    (fun _ hx _ hy => hH.midpoint_gap_le hx hy) hκ hf hs

end MeasureTheory
