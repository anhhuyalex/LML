/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcavePoincareApproximation
public import LeanMachineLearning.ForMathlib.Probability.Moments.PoincareConcentration

/-!
# Herbst's iteration for uniformly log-concave laws

The descending slope bound for an exponential of a Lipschitz test function supplies the
variance hypothesis in Herbst's iteration, including for observables defined on a convex domain.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

local notation "slope(" f ", " x ")" =>
  limsup (fun y => max (f x - f y) 0 / ‖y - x‖) (𝓝 x)

/-- The descending slope of the exponential is bounded by the Lipschitz constant of its
argument times its value at the point. -/
theorem LipschitzWith.limsup_max_exp_sub_div_dist_le
    {E : Type*} [PseudoMetricSpace E] {A : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith A f) (x : E) :
    limsup (fun y => max (Real.exp (f x) - Real.exp (f y)) 0 / dist y x) (𝓝 x) ≤
      (A : ℝ) * Real.exp (f x) := by
  have hc : IsCoboundedUnder (· ≤ ·) (𝓝 x)
      (fun y => max (Real.exp (f x) - Real.exp (f y)) 0 / dist y x) :=
    IsCoboundedUnder.of_frequently_ge
      (Eventually.of_forall fun _ => div_nonneg (le_max_right _ _) dist_nonneg).frequently
  apply limsup_le_of_le hc
  refine Eventually.of_forall fun y => div_le_of_le_mul₀ dist_nonneg (by positivity) ?_
  have hd := hf.dist_le_mul x y
  rw [dist_comm x y, Real.dist_eq] at hd
  have hsub := (le_abs_self (f x - f y)).trans hd
  have h := (Real.exp_sub_exp_le_exp_mul_sub (f x) (f y)).trans
    (mul_le_mul_of_nonneg_left hsub (Real.exp_nonneg _))
  rw [mul_left_comm, ← mul_assoc] at h
  exact max_le h (by positivity)

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure]
  {C : Set E} {H : E → ℝ} {κ : ℝ}

local notation "trunc(" n ", " f ", " x ")" => max (-(n : ℝ)) (min n (f x))

private theorem variance_exp_truncation_le_of_lipschitzWith_of_midpoint_gap
    (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith A f) (n : ℕ) (c : ℝ) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    Var[fun x => Real.exp (c * trunc(n, f, x)); G] ≤
      ((A : ℝ) ^ 2 / (2 * κ)) * c ^ 2 * ∫ x, Real.exp (2 * c * trunc(n, f, x)) ∂G := by
  let G := (μ₀.restrict C).tilted fun x => -H x
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted_restrict hC0 hZ
  let B : ℝ≥0 := ⟨|c|, abs_nonneg _⟩ * A
  let u (x : E) : ℝ := c * trunc(n, f, x)
  let g (x : E) : ℝ := Real.exp (u x)
  have hT : LipschitzWith A (fun x : E => trunc(n, f, x)) := (hf.const_min _).const_max _
  have hum (x : E) : |u x| ≤ |c| * n := by
    rw [show u x = c * trunc(n, f, x) from rfl, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨le_max_left _ _,
      max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_left _ _)⟩) (abs_nonneg _)
  have hu : LipschitzWith B u := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hT.dist_le_mul x y
    rw [Real.dist_eq] at h
    rw [Real.dist_eq, show u x - u y = c * (trunc(n, f, x) - trunc(n, f, y)) by dsimp [u]; ring,
      abs_mul, show (B : ℝ) = |c| * A from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  let D : ℝ≥0 := ⟨Real.exp (|c| * n), Real.exp_nonneg _⟩
  have hg : LipschitzWith (D * B) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hu.dist_le_mul x y
    rw [Real.dist_eq] at h
    rw [Real.dist_eq, NNReal.coe_mul, mul_assoc]
    exact (Real.abs_exp_sub_exp_le_of_abs_le (hum x) (hum y)).trans
      (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _))
  have hgD (x : E) : ‖g x‖ ≤ D := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g x from Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hum x))
  obtain ⟨hs, hv⟩ := variance_le_integral_limsup_sq_of_midpoint_gap hC hCm hZ hC0 hmid hκ hg
    (ae_of_all _ hgD)
  have hi : Integrable (fun x => g x ^ 2) G :=
    Integrable.of_bound (hg.continuous.measurable.pow_const 2).aestronglyMeasurable ((D : ℝ) ^ 2)
      (ae_of_all _ fun x => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgD x) 2)
  have hle (x : E) : slope(g, x) ^ 2 ≤ (B : ℝ) ^ 2 * g x ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (hg.locallyLipschitz.limsup_max_sub_div_norm_nonneg x)
    simpa only [dist_eq_norm] using hu.limsup_max_exp_sub_div_dist_le x
  have hsq (x : E) : g x ^ 2 = Real.exp (2 * c * trunc(n, f, x)) := by
    rw [pow_two]
    change Real.exp (u x) * Real.exp (u x) = _
    rw [← Real.exp_add]
    congr 1
    dsimp [u]
    ring
  refine hv.trans (le_trans (mul_le_mul_of_nonneg_left
    (integral_mono hs (hi.const_mul ((B : ℝ) ^ 2)) hle) (by positivity)) ?_)
  rw [integral_const_mul, show (B : ℝ) = |c| * A from rfl, mul_pow, sq_abs]
  simp_rw [hsq]
  ring_nf
  rfl

private theorem aemeasurable_and_variance_exp_truncation_le_of_lipschitzOnWith_of_midpoint_gap
    (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith A f C) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    AEMeasurable f G ∧ ∀ (n : ℕ) (c : ℝ),
      Var[fun x => Real.exp (c * trunc(n, f, x)); G] ≤
        ((A : ℝ) ^ 2 / (2 * κ)) * c ^ 2 * ∫ x, Real.exp (2 * c * trunc(n, f, x)) ∂G := by
  let G := (μ₀.restrict C).tilted fun x => -H x
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have he : f =ᵐ[G] g :=
    (ae_mem_of_tilted_restrict hCm).mono fun _ hx => hfg hx
  refine ⟨hg.continuous.measurable.aemeasurable.congr he.symm, fun n c => ?_⟩
  have hgvar := variance_exp_truncation_le_of_lipschitzWith_of_midpoint_gap
    hC hCm hZ hC0 hmid hκ hg n c
  have he₁ : (fun x => Real.exp (c * trunc(n, f, x))) =ᵐ[G]
      fun x => Real.exp (c * trunc(n, g, x)) :=
    he.mono fun x hx => congrArg (fun y => Real.exp (c * max (-(n : ℝ)) (min n y))) hx
  have he₂ : (fun x => Real.exp (2 * c * trunc(n, f, x))) =ᵐ[G]
      fun x => Real.exp (2 * c * trunc(n, g, x)) :=
    he.mono fun x hx => congrArg (fun y => Real.exp (2 * c * max (-(n : ℝ)) (min n y))) hx
  rwa [variance_congr he₁, integral_congr_ae he₂]

/-- **Herbst's bound** for observables Lipschitz on the convex support of a uniformly
log-concave law. -/
theorem integrable_and_integral_exp_mul_sub_integral_le_of_lipschitzOnWith_of_midpoint_gap
    (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith A f C)
    {lam : ℝ} (hlam : lam ^ 2 * ((A : ℝ) ^ 2 / (2 * κ)) < 4) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    let V := (A : ℝ) ^ 2 / (2 * κ)
    Integrable f G ∧ Integrable (fun x => Real.exp (lam * (f x - ∫ y, f y ∂G))) G ∧
      (∫ x, Real.exp (lam * (f x - ∫ y, f y ∂G)) ∂G) ≤
        Real.exp (lam ^ 2 * V / (2 - lam ^ 2 * V / 2)) := by
  let G := (μ₀.restrict C).tilted fun x => -H x
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted_restrict hC0 hZ
  obtain ⟨hm, hv⟩ := aemeasurable_and_variance_exp_truncation_le_of_lipschitzOnWith_of_midpoint_gap
    hC hCm hZ hC0 hmid hκ hf
  exact integrable_and_integral_exp_mul_sub_integral_le_of_variance_exp_truncation_le
    hm (fun n c _ => hv n c) hlam

/-- The centered Lipschitz observable has a subexponential MGF on the same convex domain. -/
theorem hasSubexponentialMGF_sub_integral_of_lipschitzOnWith_of_midpoint_gap
    (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith A f C) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    let V := (A : ℝ) ^ 2 / (2 * κ)
    HasSubexponentialMGF (fun x => f x - ∫ y, f y ∂G) (2 * V) (Real.sqrt (V / 2)) G := by
  let G := (μ₀.restrict C).tilted fun x => -H x
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted_restrict hC0 hZ
  obtain ⟨hm, hv⟩ := aemeasurable_and_variance_exp_truncation_le_of_lipschitzOnWith_of_midpoint_gap
    hC hCm hZ hC0 hmid hκ hf
  exact hasSubexponentialMGF_sub_integral_of_variance_exp_truncation_le hm fun n c _ => hv n c

end MeasureTheory
