/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSParameters
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Moments.NegativePart

/-!
# The Shcherbina--Tirozzi model: a priori bounds on the replica-symmetric equations

For a concave potential `u ≤ 0` which vanishes on `[τ, ∞)`, every solution `0 ≤ q < ρ` of the
replica-symmetric equations (3.69), (3.76), (3.77) satisfies `q, ρ, (ρ - q)⁻¹ ≤ C`, with `C`
depending only on `κ₀, κ₁, α₀ < 2, h₀, τ` and not on `u` (Talagrand, *Spin Glasses*, Vol. I,
Proposition 3.3.3). Here `r = Ψ(q, ρ)` and `r̄ = Ψ̄(q, ρ)` are written out with
`θ = √q z + √(ρ - q) ξ`.

The printed statement assumes only `κ ≥ κ₀`. The upper bound `κ ≤ κ₁` is necessary: for `u = 0`
one has `r = r̄ = 0` and `(ρ - q)⁻¹ = 2 κ`.

## Main declarations

* `SpinGlasses.exists_bound_of_replicaSymmetric_equations`: the common argument for a potential and
  for a hard constraint.
* `SpinGlasses.exists_bound_of_shcherbinaTirozzi_replicaSymmetric_equations`: Proposition 3.3.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

/-- The estimate behind (3.146): let `V ≥ 0` and `V' = W - V²`, and let `r = α 𝔼 V (√q z)²` and
`r̄ = α 𝔼 W (√q z)` be finite. If `r s² ≤ q` then `r - r̄ ≤ √(α / 2) / s`. -/
theorem sub_le_sqrt_div_two_mul_inv {V W : ℝ → ℝ} {α q s r rBar : ℝ} (hV0 : ∀ y, 0 ≤ V y)
    (hV2 : MemLp (fun z => V (Real.sqrt q * z)) 2 (gaussianReal 0 1))
    (hWi : Integrable (fun z => W (Real.sqrt q * z)) (gaussianReal 0 1))
    (hVd : ∀ y, HasDerivAt V (W y - V y ^ 2) y) (hα : 0 ≤ α) (hq : 0 ≤ q) (hs : 0 < s)
    (hr : r = α * ∫ z, V (Real.sqrt q * z) ^ 2 ∂(gaussianReal 0 1))
    (hrBar : rBar = α * ∫ z, W (Real.sqrt q * z) ∂(gaussianReal 0 1))
    (hrq : r * s ^ 2 ≤ q) : r - rBar ≤ Real.sqrt (α / 2) * s⁻¹ := by
  rcases hα.eq_or_lt with rfl | hαpos
  · simp [hr, hrBar]
  have hr0 : 0 ≤ r := hr ▸ mul_nonneg hα (integral_nonneg fun _ => sq_nonneg _)
  rcases hq.eq_or_lt with rfl | hqpos
  · -- `q = 0`: `V` is minimal at `0`, so `W 0 = V' 0 = 0`
    have hr00 : r = 0 := le_antisymm (nonpos_of_mul_nonpos_left hrq (pow_pos hs 2)) hr0
    have hV00 : V 0 = 0 := by
      rw [hr00] at hr
      simp only [Real.sqrt_zero, zero_mul, integral_const, probReal_univ, one_smul] at hr
      exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hr.symm).resolve_left hαpos.ne')
    have hW0 : W 0 = 0 := by
      have hmin : IsLocalMin V 0 := Filter.Eventually.of_forall fun y => hV00.trans_le (hV0 y)
      simpa [hV00] using hmin.hasDerivAt_eq_zero (hVd 0)
    rw [hr00, show rBar = 0 by simp [hrBar, hW0], sub_zero]
    positivity
  -- `q > 0`: integrate by parts in `z`
  have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.2 hqpos
  have hUd (z : ℝ) : HasDerivAt (fun z => V (Real.sqrt q * z))
      (Real.sqrt q * (W (Real.sqrt q * z) - V (Real.sqrt q * z) ^ 2)) z :=
    ((hVd (Real.sqrt q * z)).comp z ((hasDerivAt_id z).const_mul (Real.sqrt q))).congr_deriv
      (by rw [mul_one, mul_comm])
  have hL2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
  have hstein := integral_id_smul_gaussianReal_eq 1 hUd (hL2.integrable_mul hV2)
    ((hWi.sub hV2.integrable_sq).const_mul _)
  simp only [smul_eq_mul, NNReal.coe_one, one_mul, integral_const_mul] at hstein
  rw [integral_sub hWi hV2.integrable_sq] at hstein
  have hneg := neg_integral_id_mul_le_sqrt hL2 hV2 (ae_of_all _ fun z => hV0 _)
  rw [integral_min_zero_sq_gaussianReal, one_div_mul_eq_div, hstein] at hneg
  have hdiff : r - rBar = α / Real.sqrt q *
      -(Real.sqrt q * (∫ z, W (Real.sqrt q * z) ∂(gaussianReal 0 1) -
        ∫ z, V (Real.sqrt q * z) ^ 2 ∂(gaussianReal 0 1))) := by
    rw [hr, hrBar]
    field_simp
    ring
  refine hdiff.trans_le ((mul_le_mul_of_nonneg_left hneg (div_nonneg hα hsq0.le)).trans ?_)
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have h1 : 0 ≤ (∫ z, V (Real.sqrt q * z) ^ 2 ∂(gaussianReal 0 1)) / 2 :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_two
  simp only [mul_pow, div_pow, Real.sq_sqrt hq, Real.sq_sqrt h1,
    Real.sq_sqrt (by positivity : 0 ≤ α / 2), inv_pow]
  calc _ = α / 2 * (r / q) := by rw [hr]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hqpos, inv_mul_eq_div, le_div_iff₀ (pow_pos hs 2)]
  exact hrq

/-- The estimate behind (3.147): if `(c V y)² ≤ (max ((τ - y) / c) 0)² + L`,
`r = α 𝔼 V (√q z)²` and `𝔼 (min (z - τ / √q) 0)² ≤ a`, then `r (c²)² ≤ α (q a + L c²)`. -/
private theorem mul_sq_le_of_sq_mul_le {V : ℝ → ℝ} {α q c r τ L a : ℝ} (hα : 0 ≤ α)
    (hq : 0 < q) (hc : 0 < c)
    (hV : ∀ y, (c * V y) ^ 2 ≤ max ((τ - y) / c) 0 ^ 2 + L)
    (hr : r = α * ∫ z, V (Real.sqrt q * z) ^ 2 ∂(gaussianReal 0 1))
    (hmin : ∫ z, min (z - τ / Real.sqrt q) 0 ^ 2 ∂(gaussianReal 0 1) ≤ a) :
    r * (c ^ 2) ^ 2 ≤ α * (q * a + L * c ^ 2) := by
  set γ := gaussianReal 0 1 with hγ
  set b : ℝ := τ / Real.sqrt q with hb
  have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hpt : ∀ z, (c ^ 2) ^ 2 * V (Real.sqrt q * z) ^ 2 ≤
      q * min (z - b) 0 ^ 2 + L * c ^ 2 := fun z => by
    have h1 : (τ - Real.sqrt q * z) / c = Real.sqrt q / c * (b - z) := by
      rw [hb]
      field_simp
    have h2 : max (b - z) 0 = -min (z - b) 0 := by
      rw [← max_neg_neg, neg_sub, neg_zero]
    have h3 : max ((τ - Real.sqrt q * z) / c) 0 ^ 2 = q / c ^ 2 * min (z - b) 0 ^ 2 := by
      have h4 : max (Real.sqrt q / c * (b - z)) 0 = Real.sqrt q / c * max (b - z) 0 := by
        rw [mul_max_of_nonneg _ _ (div_nonneg hsq0.le hc.le), mul_zero]
      simp only [h1, h4, h2, mul_pow, div_pow, Real.sq_sqrt hq.le, neg_sq]
    calc (c ^ 2) ^ 2 * V (Real.sqrt q * z) ^ 2
        = c ^ 2 * (c * V (Real.sqrt q * z)) ^ 2 := by ring
      _ ≤ c ^ 2 * (q / c ^ 2 * min (z - b) 0 ^ 2 + L) :=
          mul_le_mul_of_nonneg_left (h3 ▸ hV _) (sq_nonneg _)
      _ = q * min (z - b) 0 ^ 2 + L * c ^ 2 := by
          field_simp
  have hmini : Integrable (fun z => min (z - b) 0 ^ 2) γ := by
    have hL2 : MemLp (id : ℝ → ℝ) 2 γ := memLp_id_gaussianReal' 2 (by simp)
    refine ((hL2.sub (memLp_const b)).integrable_sq).mono'
      (by fun_prop : Measurable fun z : ℝ => min (z - b) 0 ^ 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    simp only [norm_pow, Real.norm_eq_abs, Pi.sub_apply, id_eq]
    rw [← sq_abs (z - b)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rcases le_total (z - b) 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, abs_zero]; exact abs_nonneg _
  have hdom : Integrable (fun z => q * min (z - b) 0 ^ 2 + L * c ^ 2) γ :=
    (hmini.const_mul _).add (integrable_const _)
  have hint : (c ^ 2) ^ 2 * ∫ z, V (Real.sqrt q * z) ^ 2 ∂γ ≤ q * a + L * c ^ 2 := by
    rw [← integral_const_mul]
    refine (integral_mono_of_nonneg
      (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hdom
      (ae_of_all _ hpt)).trans ?_
    rw [integral_add_const_of_isProbabilityMeasure _ _ _ (hmini.const_mul _), integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hmin hq.le) le_rfl
  rw [hr, mul_assoc, mul_comm (∫ z, V (Real.sqrt q * z) ^ 2 ∂γ)]
  exact mul_le_mul_of_nonneg_left hint hα

/-- For `α₁ ∈ (0, 2)` there are a slope `a < 1 / α₁` and a neighbourhood of `0` on which
`𝔼 (min (z - b) 0)² < a`: the choice of constants behind (3.147). -/
theorem exists_slope_lt_inv_and_threshold {α₁ : ℝ} (hα₁0 : 0 < α₁) (hα₁2 : α₁ < 2) :
    ∃ a δ : ℝ, 0 < a ∧ a * α₁ < 1 ∧ 0 < δ ∧
      ∀ b, |b| < δ → ∫ z, min (z - b) 0 ^ 2 ∂(gaussianReal 0 1) < a := by
  set a : ℝ := (1 / 2 + α₁⁻¹) / 2 with ha
  have hinv : 1 / 2 < α₁⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ hα₁0 hα₁2
  have haα : a * α₁ < 1 := by
    have : a < α₁⁻¹ := by rw [ha]; linarith
    calc a * α₁ < α₁⁻¹ * α₁ := mul_lt_mul_of_pos_right this hα₁0
      _ = 1 := inv_mul_cancel₀ hα₁0.ne'
  have hc := (continuous_integral_min_sub_zero_sq (μ := gaussianReal 0 1)
    (memLp_id_gaussianReal' 2 (by simp))).continuousAt (x := 0)
  have h0 : ∫ z, min (z - 0) 0 ^ 2 ∂(gaussianReal 0 1) < a := by
    simp only [sub_zero, integral_min_zero_sq_gaussianReal]
    rw [ha]; linarith
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_lt_const h0)
  exact ⟨a, δ, by rw [ha]; linarith [inv_pos.2 hα₁0], haα, hδ0,
    fun b hb => hδ (by rwa [Real.dist_eq, sub_zero])⟩

/-- The bound (3.147) on `q`: from `q = (r + h²) s²`, `r = α 𝔼 V (√q z)²`, the estimate of
Lemma 3.3.8 on `V` with `c² = s ≤ (2 κ₀)⁻¹`, and the constants of
`exists_slope_lt_inv_and_threshold`. -/
theorem q_le_of_replicaSymmetric_equation {V : ℝ → ℝ}
    {α α₁ a δ τ L c s q r h h₀ κ₀ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ α₁) (hα₁0 : 0 < α₁) (ha0 : 0 ≤ a)
    (haα : a * α₁ < 1) (hδ0 : 0 < δ)
    (hδ : ∀ b, |b| < δ → ∫ z, min (z - b) 0 ^ 2 ∂(gaussianReal 0 1) < a) (hτ : 0 ≤ τ)
    (hL0 : 0 ≤ L) (hc0 : 0 < c) (hc2 : c ^ 2 = s) (hs0 : 0 < s) (hsκ : s ≤ (2 * κ₀)⁻¹)
    (hh : |h| ≤ h₀) (hq : 0 ≤ q) (hqs : q = (r + h ^ 2) * s ^ 2)
    (hV : ∀ y, (c * V y) ^ 2 ≤ max ((τ - y) / c) 0 ^ 2 + L)
    (hr : r = α * ∫ z, V (Real.sqrt q * z) ^ 2 ∂(gaussianReal 0 1)) :
    q ≤ max ((τ / δ) ^ 2 + 1)
      ((h₀ ^ 2 / (2 * κ₀) ^ 2 + α₁ * L / (2 * κ₀)) / (1 - a * α₁)) := by
  by_contra hcon
  push Not at hcon
  have hqτ : (τ / δ) ^ 2 + 1 < q := (le_max_left _ _).trans_lt hcon
  have hqpos : 0 < q := lt_of_le_of_lt (by positivity) hqτ
  have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.2 hqpos
  have hbδ : |τ / Real.sqrt q| < δ := by
    rw [abs_of_nonneg (div_nonneg hτ hsq0.le), div_lt_iff₀ hsq0]
    have h1 : τ / δ < Real.sqrt q := by
      rw [Real.lt_sqrt (div_nonneg hτ hδ0.le)]
      linarith
    rw [div_lt_iff₀ hδ0] at h1
    linarith
  have hrs := mul_sq_le_of_sq_mul_le hα0 hqpos hc0 hV hr (hδ _ hbδ).le
  rw [hc2] at hrs
  have hhs : h ^ 2 * s ^ 2 ≤ h₀ ^ 2 / (2 * κ₀) ^ 2 := by
    have h1 : h ^ 2 ≤ h₀ ^ 2 := by
      rw [← sq_abs h]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    have h2 := pow_le_pow_left₀ hs0.le hsκ 2
    rw [inv_pow] at h2
    rw [div_eq_mul_inv]
    exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
  have hLs : α * (L * s) ≤ α₁ * L / (2 * κ₀) := by
    rw [div_eq_mul_inv, mul_assoc α₁]
    exact mul_le_mul hα (mul_le_mul_of_nonneg_left hsκ hL0) (mul_nonneg hL0 hs0.le) hα₁0.le
  have haq : α * (q * a) ≤ a * α₁ * q := by
    refine (mul_le_mul_of_nonneg_right hα (mul_nonneg hq ha0)).trans_eq ?_
    ring
  have hfin : (1 - a * α₁) * q ≤ h₀ ^ 2 / (2 * κ₀) ^ 2 + α₁ * L / (2 * κ₀) := by
    have h1 : q = r * s ^ 2 + h ^ 2 * s ^ 2 := by rw [← add_mul]; exact hqs
    rw [mul_add] at hrs
    linarith
  have h1 : q ≤ (h₀ ^ 2 / (2 * κ₀) ^ 2 + α₁ * L / (2 * κ₀)) / (1 - a * α₁) := by
    rw [le_div_iff₀ (sub_pos.2 haα), mul_comm]
    exact hfin
  exact (h1.trans (le_max_right _ _)).not_gt hcon

/-- **The a priori bounds behind Proposition 3.3.3.** Let `s > 0` solve `q = (r + h²) s²` and
`s⁻¹ = 2 κ + r - r̄` with `r = α 𝔼 V (√q z)²` and `r̄ ≤ r`. If `V` satisfies the estimate of
Lemma 3.3.8 at the scale `√s` and `r - r̄ ≤ √(α / 2) / s`, then `q`, `q + s` and, for `κ ≤ κ₁`, also
`s⁻¹` are bounded by a constant that depends only on `κ₀, κ₁, α₀ < 2, h₀, τ`. This covers the
equations for a potential and for a hard constraint. -/
theorem exists_bound_of_replicaSymmetric_equations (κ₀ κ₁ α₀ h₀ τ : ℝ) (hκ₀ : 0 < κ₀)
    (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) :
    ∃ C : ℝ, ∀ (α κ h q s r rBar : ℝ) (V : ℝ → ℝ), 0 ≤ α → α ≤ α₀ → κ₀ ≤ κ → |h| ≤ h₀ →
      0 < s → q = (r + h ^ 2) * s ^ 2 → s⁻¹ = 2 * κ + r - rBar → rBar ≤ r →
      r = α * ∫ z, V (Real.sqrt q * z) ^ 2 ∂(gaussianReal 0 1) →
      (∀ y, (Real.sqrt s * V y) ^ 2 ≤ max ((τ - y) / Real.sqrt s) 0 ^ 2 + 2) →
      r - rBar ≤ Real.sqrt (α / 2) * s⁻¹ →
      q ≤ C ∧ q + s ≤ C ∧ (κ ≤ κ₁ → s⁻¹ ≤ C) := by
  -- a slope strictly between `1/2` and `1/α₁`, and the corresponding threshold of Lemma 3.3.9
  set α₁ : ℝ := max α₀ 1
  have hα₁2 : α₁ < 2 := max_lt hα₀ one_lt_two
  have hα₁0 : 0 < α₁ := one_pos.trans_le (le_max_right _ _)
  obtain ⟨a, δ, ha0, haα, hδ0, hδ⟩ := exists_slope_lt_inv_and_threshold hα₁0 hα₁2
  set Q : ℝ := max ((τ / δ) ^ 2 + 1)
    ((h₀ ^ 2 / (2 * κ₀) ^ 2 + α₁ * 2 / (2 * κ₀)) / (1 - a * α₁))
  refine ⟨max (Q + (2 * κ₀)⁻¹) (2 * κ₁ / (1 - Real.sqrt (α₁ / 2))),
    fun α κ h q s r rBar V hα0 hα hκ hh hs hqs hs_inv hrr hr hV hdiff => ?_⟩
  have hαα₁ : α ≤ α₁ := hα.trans (le_max_left _ _)
  have hr0 : 0 ≤ r := hr ▸ mul_nonneg hα0 (integral_nonneg fun _ => sq_nonneg _)
  have hsκ : s ≤ (2 * κ₀)⁻¹ := by
    rw [← inv_inv s, hs_inv]
    exact inv_anti₀ (by positivity) (by linarith only [hκ, hrr])
  have hqQ : q ≤ Q := q_le_of_replicaSymmetric_equation hα0 hαα₁ hα₁0 ha0.le haα hδ0 hδ hτ
    zero_le_two (Real.sqrt_pos.2 hs) (Real.sq_sqrt hs.le) hs hsκ hh
    (hqs ▸ mul_nonneg (add_nonneg hr0 (sq_nonneg _)) (sq_nonneg _)) hqs hV hr
  refine ⟨hqQ.trans ((le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)),
    (add_le_add hqQ hsκ).trans (le_max_left _ _), fun hκ1 => le_trans ?_ (le_max_right _ _)⟩
  have hsq2 : Real.sqrt (α₁ / 2) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    linarith only [hα₁2]
  have h1 : Real.sqrt (α / 2) * s⁻¹ ≤ Real.sqrt (α₁ / 2) * s⁻¹ :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hαα₁])) (inv_nonneg.2 hs.le)
  rw [le_div_iff₀ (sub_pos.2 hsq2), mul_sub, mul_one, mul_comm s⁻¹]
  linarith only [h1, hdiff, hs_inv, hκ1]

/-- **Proposition 3.3.3:** every solution of the replica-symmetric equations satisfies
`0 ≤ q < ρ`, `q ≤ C` and `ρ ≤ C`, and `(ρ - q)⁻¹ ≤ C` under the necessary upper bound
`κ ≤ κ₁`,
uniformly over the concave potentials `u ≤ 0` vanishing on `[τ, ∞)`. The inequalities
`0 ≤ q < ρ` follow from the equations and need not be assumed. -/
theorem exists_bound_of_shcherbinaTirozzi_replicaSymmetric_equations (κ₀ κ₁ α₀ h₀ τ : ℝ)
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) :
    ∃ C : ℝ, ∀ (α κ h q ρ r rBar : ℝ) (u : ℝ → ℝ) (D D₂ : ℝ), 0 ≤ α → α ≤ α₀ → κ₀ ≤ κ →
      |h| ≤ h₀ → ConcaveOn ℝ univ u →
      (∀ x, τ ≤ x → u x = 0) → Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D₂) →
      r = shcherbinaTirozziR u α q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q)) →
      ρ = (2 * κ + r - rBar)⁻¹ + (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 →
      q = (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 →
      0 ≤ q ∧ q < ρ ∧ q ≤ C ∧ ρ ≤ C ∧ (κ ≤ κ₁ → (ρ - q)⁻¹ ≤ C) := by
  obtain ⟨C, hC⟩ := exists_bound_of_replicaSymmetric_equations κ₀ κ₁ α₀ h₀ τ hκ₀ hα₀ hτ
  refine ⟨C, fun α κ h q ρ r rBar u D D₂ hα0 hα hκ hh huc huτ hu1 hu2 hD hD₂ hr hrBar hρ hqe => ?_⟩
  -- `r̄ ≤ r`, so the denominator is at least `2 κ`; the equations then give `0 ≤ q < ρ`
  have hrr : rBar ≤ r := by
    rw [hr, hrBar]
    exact mul_le_mul_of_nonneg_left (integral_deriv_two_add_sq_div_le_integral_sq_div
      (μ := gaussianReal 0 1) huc hu1 hu2 hD hD₂ (a := fun z => Real.sqrt q * z)
      (by fun_prop) (Real.sqrt (ρ - q))) hα0
  have hr0 : 0 ≤ r := hr ▸ mul_nonneg hα0 (integral_nonneg fun _ => sq_nonneg _)
  have hq : 0 ≤ q := hqe ▸ div_nonneg (add_nonneg hr0 (sq_nonneg h)) (sq_nonneg _)
  have hgap : ρ - q = (2 * κ + r - rBar)⁻¹ := by linarith only [hρ, hqe]
  have hs : 0 < ρ - q := hgap ▸ inv_pos.2 (by linarith only [hκ₀, hκ, hrr])
  have hqs : q = (r + h ^ 2) * (ρ - q) ^ 2 := by rwa [hgap, inv_pow, ← div_eq_mul_inv]
  -- the smoothing of `u`, with `V = (log Z)'` and `V' = W - V²`
  let Z : ℝ → ℝ := fun y =>
    ∫ ξ, Real.exp (u (y + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)
  let V : ℝ → ℝ := fun y => (∫ ξ, deriv u (y + Real.sqrt (ρ - q) * ξ) *
    Real.exp (u (y + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) / Z y
  let W : ℝ → ℝ := fun y => (∫ ξ, (deriv (deriv u) (y + Real.sqrt (ρ - q) * ξ) +
      deriv u (y + Real.sqrt (ρ - q) * ξ) ^ 2) *
    Real.exp (u (y + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) / Z y
  replace hr : r = α * ∫ z, V (Real.sqrt q * z) ^ 2 ∂(gaussianReal 0 1) := hr
  replace hrBar : rBar = α * ∫ z, W (Real.sqrt q * z) ∂(gaussianReal 0 1) := hrBar
  have hum : Measurable u := hu1.continuous.measurable
  have hu'0 := huc.deriv_nonneg_of_forall_ge_eq huτ
  have hdiff := sub_le_sqrt_div_two_mul_inv (V := V) (W := W)
    (fun y => div_nonneg (integral_nonneg fun ξ => mul_nonneg (hu'0 _) (Real.exp_pos _).le)
      (integral_nonneg fun _ => (Real.exp_pos _).le))
    (memLp_integral_mul_exp_comp_add_div_of_abs_le hum (measurable_deriv u) (by fun_prop)
      (Real.sqrt (ρ - q)) hD 2)
    ((memLp_integral_mul_exp_comp_add_div_of_abs_le hum ((measurable_deriv (deriv u)).add
      ((measurable_deriv u).pow_const 2)) (by fun_prop) (Real.sqrt (ρ - q))
        (abs_deriv_deriv_add_sq_deriv_le hD hD₂) 1).integrable le_rfl)
    (fun y => (hasDerivAt_log_integral_exp_comp_add_gaussianReal hu1 hu2
      (huc.le_of_forall_ge_eq huτ) hD hD₂ _ y).2.2) hα0 hq hs hr hrBar
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg h)) (sq_nonneg _)).trans_eq
      hqs.symm)
  obtain ⟨h1, h2, h3⟩ := hC α κ h q (ρ - q) r rBar V hα0 hα hκ hh hs hqs (by rw [hgap, inv_inv]) hrr
    hr (fun y => by
      rw [← mul_div_assoc]
      exact sq_mul_integral_deriv_mul_exp_div_le hu1 (huc.monotone_of_forall_ge_eq huτ) huτ hD
        (Real.sqrt_pos.2 hs) y) hdiff
  exact ⟨hq, sub_pos.1 hs, h1, by rwa [add_sub_cancel] at h2, h3⟩

end SpinGlasses
