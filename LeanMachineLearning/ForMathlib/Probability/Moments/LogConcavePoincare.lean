/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Semicontinuity.Basic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcaveConcentration
public import LeanMachineLearning.ForMathlib.Probability.Moments.VarianceApproximation

/-!
# Brascamp--Lieb Poincaré inequality

For a uniformly log-concave probability measure, a bounded Lipschitz function has variance bounded
by the integral of its squared descending slope. The proof applies Prékopa--Leindler to
exponentials of the test function, with a penalty given by a finite-radius slope.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

private theorem variance_mul_sq_le_exp_mul_integral_mul_sub_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : MemLp g 2 μ) (t : ℝ)
    (hp : Integrable (fun x => Real.exp (t * g x)) μ)
    (hm : Integrable (fun x => Real.exp (-(t * g x))) μ) :
    t ^ 2 * Var[g; μ] ≤
      (∫ x, Real.exp (t * g x) ∂μ) * (∫ x, Real.exp (-(t * g x)) ∂μ) - 1 := by
  have hd : MemLp (fun z : Ω × Ω => g z.1 - g z.2) 2 (μ.prod μ) :=
    (hg.comp_fst μ).sub (hg.comp_snd μ)
  have hpoint (z : Ω × Ω) : t ^ 2 * (g z.1 - g z.2) ^ 2 ≤
      Real.exp (t * g z.1) * Real.exp (-(t * g z.2)) +
        Real.exp (-(t * g z.1)) * Real.exp (t * g z.2) - 2 := by
    rw [← mul_pow, ← Real.exp_add, ← Real.exp_add,
      show t * g z.1 + -(t * g z.2) = t * (g z.1 - g z.2) by ring,
      show -(t * g z.1) + t * g z.2 = -(t * (g z.1 - g z.2)) by ring]
    exact sq_le_exp_add_exp_neg_sub_two _
  have h := integral_mono (hd.integrable_sq.const_mul (t ^ 2))
    (((hp.mul_prod hm).add (hm.mul_prod hp)).sub (integrable_const (2 : ℝ))) hpoint
  simp only [Pi.sub_apply, Pi.add_apply] at h
  have hs := integral_sub ((hp.mul_prod hm).add (hm.mul_prod hp)) (integrable_const (2 : ℝ))
  simp only [Pi.add_apply] at hs
  rw [integral_const_mul, integral_prod_sq_sub_eq_two_mul_variance hg, hs,
    integral_add (hp.mul_prod hm) (hm.mul_prod hp),
    integral_prod_mul (μ := μ) (ν := μ)
      (fun x => Real.exp (t * g x)) (fun x => Real.exp (-(t * g x))),
    integral_prod_mul (μ := μ) (ν := μ)
      (fun x => Real.exp (-(t * g x))) (fun x => Real.exp (t * g x))] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith


private theorem variance_le_mul_integral_of_integral_exp_sub_mul_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g k : Ω → ℝ} (hg : AEStronglyMeasurable g μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, ‖g x‖ ≤ B) (hk : Integrable k μ) (hk₀ : 0 ≤ᵐ[μ] k)
    {t : ℝ} (ht : 0 < t)
    (hprod : (∫ x, Real.exp (t * g x - t ^ 2 * k x) ∂μ) *
      (∫ x, Real.exp (-(t * g x)) ∂μ) ≤ 1) :
    Var[g; μ] ≤ Real.exp (2 * t * B) * ∫ x, k x ∂μ := by
  have hp (x : Ω) (hx : ‖g x‖ ≤ B) : Real.exp (t * g x) ≤ Real.exp (t * B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) ht.le)
  have hm (x : Ω) (hx : ‖g x‖ ≤ B) : Real.exp (-(t * g x)) ≤ Real.exp (t * B) := by
    rw [← mul_neg]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hx) ht.le)
  have hp' := integrable_exp_of_ae_le (hg.aemeasurable.const_mul t)
    (hB.mono fun x hx => mul_le_mul_of_nonneg_left ((le_abs_self (g x)).trans hx) ht.le)
  have hm' : Integrable (fun x => Real.exp (-(t * g x))) μ := by
    simpa only [Pi.neg_apply] using integrable_exp_of_ae_le (hg.aemeasurable.const_mul t).neg
      (hB.mono fun x hx => by
        change -(t * g x) ≤ t * B
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hx) ht.le)
  have hpen : Integrable (fun x => Real.exp (t * g x - t ^ 2 * k x)) μ := by
    simpa only [Pi.sub_apply] using integrable_exp_of_ae_le
      ((hg.aemeasurable.const_mul t).sub (hk.aemeasurable.const_mul (t ^ 2))) (C := t * B) (by
        filter_upwards [hB, hk₀] with x hx hx₀
        change t * g x - t ^ 2 * k x ≤ t * B
        exact (sub_le_self _ (mul_nonneg (sq_nonneg _) hx₀)).trans
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) ht.le))
  -- Compare the two exponential moments using 1 - exp(-u) ≤ u for u ≥ 0.
  have hloss : (∫ x, Real.exp (t * g x) ∂μ) -
      (∫ x, Real.exp (t * g x - t ^ 2 * k x) ∂μ) ≤
        (t ^ 2 * Real.exp (t * B)) * ∫ x, k x ∂μ := by
    rw [← integral_sub hp' hpen, ← integral_const_mul]
    apply integral_mono_ae (hp'.sub hpen) (hk.const_mul _)
    filter_upwards [hB, hk₀] with x hx hx₀
    change Real.exp (t * g x) - Real.exp (t * g x - t ^ 2 * k x) ≤
      (t ^ 2 * Real.exp (t * B)) * k x
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← mul_one_sub]
    have hexp := Real.add_one_le_exp (-(t ^ 2 * k x))
    calc
      _ ≤ Real.exp (t * g x) * (t ^ 2 * k x) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ Real.exp (t * B) * (t ^ 2 * k x) :=
        mul_le_mul_of_nonneg_right (hp x hx) (mul_nonneg (sq_nonneg t) hx₀)
      _ = _ := by ring
  have hmb : (∫ x, Real.exp (-(t * g x)) ∂μ) ≤ Real.exp (t * B) := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hm' (integrable_const (Real.exp (t * B))) (hB.mono hm)
  have hmb₀ : 0 ≤ ∫ x, Real.exp (-(t * g x)) ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
  have hk₁ : 0 ≤ ∫ x, k x ∂μ := integral_nonneg_of_ae hk₀
  have hvar := variance_mul_sq_le_exp_mul_integral_mul_sub_one (MemLp.of_bound hg B hB) t hp' hm'
  apply le_of_mul_le_mul_left _ (show 0 < t ^ 2 by positivity)
  calc
    t ^ 2 * Var[g; μ] ≤ _ := hvar
    _ ≤ ((∫ x, Real.exp (t * g x) ∂μ) - (∫ x, Real.exp (t * g x - t ^ 2 * k x) ∂μ)) *
        (∫ x, Real.exp (-(t * g x)) ∂μ) := by linarith only [hprod]
    _ ≤ ((t ^ 2 * Real.exp (t * B)) * ∫ x, k x ∂μ) * Real.exp (t * B) :=
      mul_le_mul hloss hmb hmb₀ (by positivity)
    _ = t ^ 2 * (Real.exp (2 * t * B) * ∫ x, k x ∂μ) := by
      rw [show 2 * t * B = t * B + t * B by ring, Real.exp_add]
      ring



local notation "descent(" g ", " x ", " h ")" => max (g x - g (x + h)) 0 / ‖h‖
local notation "descentSup(" E ", " g ", " x ", " r ")" =>
  ⨆ h : {h : E // ‖h‖ ≤ r}, descent(g, x, (Subtype.val h))
local notation "radius(" n ")" => (1 / ((n : ℝ) + 1))
local notation "slope(" g ", " x ")" =>
  limsup (fun y => max (g x - g y) 0 / ‖y - x‖) (𝓝 x)

section Slope

variable {E : Type*} [NormedAddCommGroup E] {A : ℝ≥0} {g : E → ℝ}

private theorem descent_le (hg : LipschitzWith A g) (x h : E) :
    descent(g, x, h) ≤ A := by
  have hbound : g x - g (x + h) ≤ (A : ℝ) * ‖h‖ := by
    have hdist := hg.dist_le_mul x (x + h)
    rw [show dist x (x + h) = ‖h‖ by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left], Real.dist_eq] at hdist
    exact (le_abs_self _).trans hdist
  exact div_le_of_le_mul₀ (norm_nonneg _) A.coe_nonneg
    (max_le hbound (mul_nonneg A.coe_nonneg (norm_nonneg _)))

private theorem bddAbove_range_descent (hg : LipschitzWith A g) (x : E) (r : ℝ) :
    BddAbove (range fun h : {h : E // ‖h‖ ≤ r} => descent(g, x, h.val)) :=
  ⟨A, by rintro _ ⟨h, rfl⟩; exact descent_le hg x h.val⟩

private theorem descentSup_nonneg (hg : LipschitzWith A g) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ descentSup(E, g, x, r) :=
  (div_nonneg (le_max_right _ _) (norm_nonneg _)).trans
    (le_ciSup (bddAbove_range_descent hg x r)
      (⟨0, by simpa using hr⟩ : {h : E // ‖h‖ ≤ r}))

private theorem descentSup_le (hg : LipschitzWith A g) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    descentSup(E, g, x, r) ≤ A := by
  have : Nonempty {h : E // ‖h‖ ≤ r} := ⟨⟨0, by simpa using hr⟩⟩
  exact ciSup_le fun h => descent_le hg x h.val

private theorem measurable_descentSup [MeasurableSpace E] [OpensMeasurableSpace E]
    (hg : LipschitzWith A g) (r : ℝ) :
    Measurable (fun x => descentSup(E, g, x, r)) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup
    (f := fun (h : {h : E // ‖h‖ ≤ r}) (x : E) => descent(g, x, h.val))
    (fun x => bddAbove_range_descent hg x r)
  intro h
  exact (((hg.continuous.sub (hg.continuous.comp (continuous_id.add continuous_const))).max
    continuous_const).div_const _).lowerSemicontinuous

private theorem tendsto_descentSup (hg : LipschitzWith A g) (x : E) :
    Tendsto (fun n : ℕ => descentSup(E, g, x, radius(n))) atTop (𝓝 slope(g, x)) := by
  have hr (n : ℕ) : 0 ≤ radius(n) := by positivity
  have hbdd : BddBelow (range fun n : ℕ => descentSup(E, g, x, radius(n))) :=
    ⟨0, fun _ ⟨n, hn⟩ => hn ▸ descentSup_nonneg hg x (hr n)⟩
  have anti : Antitone (fun n : ℕ => descentSup(E, g, x, radius(n))) := by
    intro n m hnm
    have hnm' : radius(m) ≤ radius(n) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    have : Nonempty {h : E // ‖h‖ ≤ radius(m)} := ⟨⟨0, by simpa using hr m⟩⟩
    refine ciSup_le fun h => le_ciSup (bddAbove_range_descent hg x (radius(n)))
      ⟨h.val, h.property.trans hnm'⟩
  have hle (y : E) : max (g x - g y) 0 / ‖y - x‖ ≤ A := by
    simpa only [add_sub_cancel] using descent_le hg x (y - x)
  -- Including the zero displacement makes the slope zero at an isolated point.
  have hco : IsCoboundedUnder (· ≤ ·) (𝓝 x) (fun y => max (g x - g y) 0 / ‖y - x‖) :=
    IsCoboundedUnder.of_frequently_ge
      (Eventually.frequently (Eventually.of_forall fun _ =>
        div_nonneg (le_max_right _ _) (norm_nonneg _)))
  have heq : (⨅ n : ℕ, descentSup(E, g, x, radius(n))) = slope(g, x) := by
    apply le_antisymm
    · have hbounded := isBoundedUnder_of_eventually_le (f := 𝓝 x) (Eventually.of_forall hle)
      refine le_limsup_of_le hbounded fun b hb => ?_
      obtain ⟨n, -, hn⟩ := Metric.nhds_basis_closedBall_inv_nat_succ.mem_iff.mp hb
      have : Nonempty {h : E // ‖h‖ ≤ radius(n)} := ⟨⟨0, by simpa using hr n⟩⟩
      refine (ciInf_le hbdd n).trans (ciSup_le fun h => ?_)
      have hx : x + h.val ∈ Metric.closedBall x (radius(n)) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact h.property
      have hh := hn hx
      change max (g x - g (x + h.val)) 0 / ‖x + h.val - x‖ ≤ b at hh
      simpa only [add_sub_cancel_left] using hh
    · refine le_ciInf fun n => limsup_le_of_le hco ?_
      filter_upwards [Metric.closedBall_mem_nhds x (show 0 < radius(n) by positivity)] with y hy
      have hy' : ‖y - x‖ ≤ radius(n) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have h := le_ciSup (bddAbove_range_descent hg x (radius(n)))
        (⟨y - x, hy'⟩ : {h : E // ‖h‖ ≤ radius(n)})
      simpa only [add_sub_cancel] using h
  rw [← heq]
  exact tendsto_atTop_ciInf anti hbdd

/-- The nonnegative descending slope of a Lipschitz function is measurable. -/
theorem _root_.LipschitzWith.measurable_limsup_max_sub_div_norm
    [MeasurableSpace E] [OpensMeasurableSpace E] (hg : LipschitzWith A g) :
    Measurable (fun x => slope(g, x)) :=
  measurable_of_tendsto_metrizable (fun n => measurable_descentSup hg (radius(n)))
    (tendsto_pi_nhds.mpr (tendsto_descentSup hg))

/-- The squared descending slope of a Lipschitz function is integrable for any finite measure. -/
theorem _root_.LipschitzWith.integrable_limsup_max_sub_div_norm_sq
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hg : LipschitzWith A g) :
    Integrable (fun x => slope(g, x) ^ 2) μ := by
  have hm : Measurable (fun x => slope(g, x) ^ 2) :=
    hg.measurable_limsup_max_sub_div_norm.pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((A : ℝ) ^ 2) (ae_of_all _ fun x => ?_)
  exact le_of_tendsto ((tendsto_descentSup hg x).pow 2).norm (Eventually.of_forall fun n => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (descentSup_nonneg hg x (by positivity))
      (descentSup_le hg x (by positivity)) 2)

end Slope


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure]
  {C : Set E} {H : E → ℝ} {κ : ℝ}

private theorem integral_exp_mul_integral_exp_le_one_of_midpoint_gap
    (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    {U V : E → ℝ} (hUm : AEMeasurable U (μ₀.restrict C)) (hVm : AEMeasurable V (μ₀.restrict C))
    (hUV : ∀ x ∈ C, ∀ y ∈ C, U x + V y ≤ κ / 2 * ‖x - y‖ ^ 2) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    (∫ x, Real.exp (U x) ∂G) * (∫ y, Real.exp (V y) ∂G) ≤ 1 := by
  let G := (μ₀.restrict C).tilted fun x => -H x
  let Z := ∫ x in C, Real.exp (-H x) ∂μ₀
  have : NeZero (μ₀.restrict C) := ⟨mt Measure.restrict_eq_zero.1 hC0⟩
  have hZpos : 0 < Z := integral_exp_pos hZ
  let F (q : E → ℝ) (x : E) := ENNReal.ofReal (Real.exp (q x - H x))
  have hH : AEMeasurable H (μ₀.restrict C) := by
    have hm : AEMeasurable (fun x => -Real.log (Real.exp (-H x))) (μ₀.restrict C) :=
      hZ.aemeasurable.log.neg
    simpa only [Real.log_exp, neg_neg] using hm
  have hF (q : E → ℝ) (hqm : AEMeasurable q (μ₀.restrict C)) :
      AEMeasurable (C.indicator (F q)) μ₀ :=
    (aemeasurable_indicator_iff hCm).mpr (hqm.sub hH).exp.ennreal_ofReal
  have hh : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have key := lintegral_prekopa_leindler_addHaar μ₀ (s := 1 / 2) (by norm_num) (by norm_num)
    (hF U hUm) (hF V hVm) (hF (fun _ => 0) aemeasurable_const) fun x y => by
      rw [hh]
      by_cases hx : x ∈ C
      swap
      · simp [hx]
      by_cases hy : y ∈ C
      swap
      · simp [hy]
      have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ C :=
        hC hx hy (by norm_num) (by norm_num) (by norm_num)
      rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hm]
      dsimp only [F]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
        ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 _)
      have h := hmid x hx y hy
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_add] at h
      nlinarith [hUV x hx y hy]
  rw [hh, lintegral_indicator hCm, lintegral_indicator hCm, lintegral_indicator hCm] at key
  have h2 := ENNReal.rpow_le_rpow key (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
    ENNReal.rpow_two] at h2
  let z := ENNReal.ofReal Z⁻¹
  have hz (q : E → ℝ) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (q x)) ∂G) = z * ∫⁻ x in C, F q x ∂μ₀ := by
    rw [lintegral_tilted, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    change ENNReal.ofReal (Real.exp (-H x) / Z) * ENNReal.ofReal (Real.exp (q x)) =
      z * ENNReal.ofReal (Real.exp (q x - H x))
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hZpos.le), mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    rw [sub_eq_add_neg, add_comm (q x)]
  have hnorm : z * ∫⁻ x in C, F (fun _ => 0) x ∂μ₀ = 1 := by
    have he := (ofReal_integral_eq_lintegral_ofReal hZ
      (ae_of_all _ fun x => (Real.exp_pos (-H x)).le)).symm
    simp only [F, zero_sub]
    rw [he, ← ENNReal.ofReal_mul (inv_nonneg.2 hZpos.le), inv_mul_cancel₀ hZpos.ne',
      ENNReal.ofReal_one]
  have hi := mul_le_mul_right h2 (z ^ 2)
  rw [← mul_pow, hnorm, one_pow, pow_two, mul_mul_mul_comm,
    ← hz U, ← hz V] at hi
  have hG : G ≪ μ₀.restrict C := tilted_absolutelyContinuous _ _
  have hi' := ENNReal.toReal_mono ENNReal.one_ne_top hi
  rwa [ENNReal.toReal_mul, ENNReal.toReal_one,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (hUm.mono_ac hG).exp.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (hVm.mono_ac hG).exp.aestronglyMeasurable] at hi'


private theorem variance_le_integral_descentSup_sq
    (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith A g)
    {B : ℝ} (hB : ∀ᵐ x ∂(μ₀.restrict C).tilted (fun x => -H x), ‖g x‖ ≤ B) {r : ℝ} (hr : 0 < r) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    Var[g; G] ≤ (2 * κ)⁻¹ * ∫ x, descentSup(E, g, x, r) ^ 2 ∂G := by
  let G := (μ₀.restrict C).tilted fun x => -H x
  let k : E → ℝ := fun x => descentSup(E, g, x, r) ^ 2 / (2 * κ)
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted_restrict hC0 hZ
  have hkm : Measurable k := ((measurable_descentSup hg r).pow_const 2).div_const _
  have hk₀ (x : E) : 0 ≤ k x := div_nonneg (sq_nonneg _) (by positivity)
  have hk : Integrable k G := by
    refine Integrable.of_bound hkm.aestronglyMeasurable ((A : ℝ) ^ 2 / (2 * κ)) ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hk₀ x)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (descentSup_nonneg hg x hr.le) (descentSup_le hg x hr.le) 2) (by positivity)
  have hbound (x y : E) : g x - g y ≤ (A : ℝ) * ‖y - x‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact (le_abs_self _).trans (by simpa only [Real.dist_eq] using hg.dist_le_mul x y)
  have hlocal (x y : E) (hy : ‖y - x‖ ≤ r) : g x - g y ≤ descentSup(E, g, x, r) * ‖y - x‖ := by
    by_cases hxy : y = x
    · simp [hxy]
    have hd : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have h := le_ciSup (bddAbove_range_descent hg x r)
      (⟨y - x, hy⟩ : {h : E // ‖h‖ ≤ r})
    simp only [add_sub_cancel] at h
    exact (le_max_left _ _).trans ((div_le_iff₀ hd).mp h)
  -- At distances beyond the radius, the quadratic term bounds the global Lipschitz estimate.
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (A : ℝ) < κ * r / 2 := by
    have hcont : Continuous fun t : ℝ => t * (A : ℝ) := continuous_id.mul continuous_const
    exact (hcont.continuousAt.eventually_lt continuousAt_const (by simpa using mul_pos hκ hr)
      ).filter_mono nhdsWithin_le_nhds
  have hevent' : ∀ᶠ t : ℝ in 𝓝[>] 0, Var[g; G] ≤ Real.exp (2 * t * B) * ∫ x, k x ∂G := by
    filter_upwards [hevent, (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)] with t htA ht
    have ht₀ : 0 < t := ht
    have hprod := integral_exp_mul_integral_exp_le_one_of_midpoint_gap hC hCm hZ hC0 hmid
      ((hg.continuous.measurable.const_mul t).sub (hkm.const_mul (t ^ 2))).aemeasurable
      (hg.continuous.measurable.const_mul t).neg.aemeasurable (fun x _ y _ => by
        simp only [Pi.sub_apply, Pi.neg_apply]
        rw [show t * g x - t ^ 2 * k x + -(t * g y) =
          t * (g x - g y) - t ^ 2 * k x by ring, ← norm_sub_rev]
        by_cases hxy : ‖y - x‖ ≤ r
        · let d := ‖y - x‖
          let L := descentSup(E, g, x, r)
          have hp : t * (g x - g y) ≤ t * (L * d) :=
            mul_le_mul_of_nonneg_left (hlocal x y hxy) ht₀.le
          refine (sub_le_sub_right hp _).trans ?_
          change t * (L * d) - t ^ 2 * (L ^ 2 / (2 * κ)) ≤ κ / 2 * d ^ 2
          field_simp
          nlinarith [sq_nonneg (t * L - κ * d)]
        · have hh : t * (A : ℝ) ≤ κ / 2 * ‖y - x‖ := by
            calc
              _ ≤ κ / 2 * r := by linarith only [htA]
              _ ≤ _ := mul_le_mul_of_nonneg_left (lt_of_not_ge hxy).le (by positivity)
          calc
            _ ≤ t * ((A : ℝ) * ‖y - x‖) :=
              (sub_le_self _ (mul_nonneg (sq_nonneg _) (hk₀ x))).trans
                (mul_le_mul_of_nonneg_left (hbound x y) ht₀.le)
            _ = (t * (A : ℝ)) * ‖y - x‖ := by ring
            _ ≤ _ := by simpa only [pow_two, mul_assoc] using
              mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    exact variance_le_mul_integral_of_integral_exp_sub_mul_le_one
      hg.continuous.measurable.aestronglyMeasurable hB hk (ae_of_all _ hk₀) ht₀ hprod
  have hlim : Tendsto (fun t : ℝ => Real.exp (2 * t * B) * ∫ x, k x ∂G)
      (𝓝[>] 0) (𝓝 (∫ x, k x ∂G)) := by
    have hc : Continuous (fun t : ℝ => Real.exp (2 * t * B) * ∫ x, k x ∂G) :=
      (Real.continuous_exp.comp (show Continuous (fun t : ℝ => 2 * t * B) by fun_prop)).mul
        continuous_const
    have ht := hc.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)
    unfold ContinuousWithinAt at ht
    simpa only [mul_zero, zero_mul, Real.exp_zero, one_mul] using ht
  have h := ge_of_tendsto hlim hevent'
  change Var[g; G] ≤ _
  simp only [k, div_eq_mul_inv, integral_mul_const] at h
  rwa [mul_comm] at h

/-- **Brascamp--Lieb Poincaré inequality** (Talagrand, Vol. I, (3.157)).
For the probability measure with density proportional to `exp (-H)` on a convex set,
an essentially bounded Lipschitz function has variance at most `(2 * κ)⁻¹` times the
integral of its squared descending slope. The midpoint gap of `H` on the set is
at least `κ * ‖(x - y) / 2‖ ^ 2`. -/
theorem variance_le_integral_limsup_sq_of_midpoint_gap
    (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith A g)
    {B : ℝ} (hB : ∀ᵐ x ∂(μ₀.restrict C).tilted (fun x => -H x), ‖g x‖ ≤ B) :
    let G := (μ₀.restrict C).tilted fun x => -H x
    Integrable (fun x => slope(g, x) ^ 2) G ∧
      Var[g; G] ≤ (2 * κ)⁻¹ * ∫ x, slope(g, x) ^ 2 ∂G := by
  let G := (μ₀.restrict C).tilted fun x => -H x
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted_restrict hC0 hZ
  have hm (n : ℕ) : Measurable (fun x => descentSup(E, g, x, radius(n)) ^ 2) :=
    (measurable_descentSup hg _).pow_const 2
  have hlim (x : E) : Tendsto (fun n : ℕ => descentSup(E, g, x, radius(n)) ^ 2) atTop
      (𝓝 (slope(g, x) ^ 2)) :=
    (tendsto_descentSup hg x).pow 2
  have hb (n : ℕ) (x : E) : ‖descentSup(E, g, x, radius(n)) ^ 2‖ ≤ (A : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (descentSup_nonneg hg x (by positivity))
      (descentSup_le hg x (by positivity)) 2
  refine ⟨hg.integrable_limsup_max_sub_div_norm_sq, ?_⟩
  have hi := tendsto_integral_of_dominated_convergence (μ := G) (fun _ => (A : ℝ) ^ 2)
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ hlim)
  apply ge_of_tendsto (hi.const_mul (2 * κ)⁻¹)
  exact Eventually.of_forall fun n =>
    variance_le_integral_descentSup_sq hC hCm hZ hC0 hmid hκ hg hB
      (show 0 < radius(n) by positivity)

end MeasureTheory
