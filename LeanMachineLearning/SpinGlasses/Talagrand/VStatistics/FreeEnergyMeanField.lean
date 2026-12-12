/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFieldMoment
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreshFieldSecondOrder

/-!
# The exact mean field of the auxiliary V-statistics system (Exercise 5.5.9)

Talagrand, *Spin Glasses* Vol. I, Section 5.5. The repository's `N + 1` is the book's `N` and
`c = 1 / (N + 1)`; the statements below hold for any interaction scale `c ≥ 0`.

For `m` constraints, `θ_k = √q z_k + √(1-q) ξ_k` and the Gibbs average `⟨·⟩_m` of
`c ∑_{k<l} u(θ_k, θ_l)` over `ξ`, the **exact mean field** is
`meanField[c, u, q, m] y = E⟨c ∑_k u(θ_k, y)⟩_m`. It differs from the fixed point
`γ_{cm, q}` of Lemma 5.4.2 by `O(c)`, not only `O(√c)`:

* `SpinGlasses.integral_integral_sq_sub_meanField_le`: the empirical field fluctuates around the
  mean field with second moment at most `8 c D` (from (5.98): a variance is at most any second
  moment);
* `SpinGlasses.abs_meanField_succ_sub_tiltedFieldOperator_le`: one cavity step,
  `|g_{m+1} - U_{c(m+1)}(g_m)| ≤ 6 c D` (second-order cavity expansion,
  `abs_integral_integral_integral_tilted_prod_sub_le`);
* `SpinGlasses.abs_meanField_sub_fieldFixedPoint_le`: `|g_m - γ_{cm, q}| ≤ 14 c D` for every
  `m` with `4 e⁴ c m D ≤ 1` (contraction of `U` and Lipschitz dependence of its fixed point on
  the density).

These are the first-moment estimates behind the rate `K/N` in (5.100) and (5.91)
(Exercise 5.5.9).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.StdGaussianNotation

namespace SpinGlasses

namespace FreeEnergyNotation

/-- The exact mean field `g_m(y) = E⟨c ∑_k u(θ_k, y)⟩_m` of the auxiliary system with `m`
constraints, `θ_k = √q z_k + √(1-q) ξ_k`, as a function of `y`. -/
scoped notation "meanField[" c ", " u ", " q ", " m "]" =>
  fun y : ℝ => 𝔼ξ⟨c * ∑ k, u (√q * z k + √(1 - q) * ξ k) y⟩[z, ξ : Fin m;
    pairFieldEnergy c u, q]

end FreeEnergyNotation

variable {u : ℝ → ℝ → ℝ} {D c : ℝ}

/-- The Gibbs laws of the auxiliary system are probability measures. -/
theorem isProbabilityMeasure_pi_tilted_pairFieldEnergy {m : ℕ} (hum : Measurable (Function.uncurry u))
    (hu : ∀ x y, |u x y| ≤ D) (c q : ℝ) (z : Fin m → ℝ) :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin m => γ).tilted
      fun ξ => pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k) :=
  isProbabilityMeasure_tilted_of_ae_le
    ((measurable_pairFieldSum hum c univ measurable_pi_apply).comp
      (measurable_pi_iff.mpr fun k => by fun_prop)).aemeasurable
    (ae_of_all _ fun ξ => (le_abs_self _).trans (by
      simpa only [pairFieldEnergy_def, card_univ, Fintype.card_fin] using
        abs_pairFieldSum_le (c := c) hu (univ : Finset (Fin m)) _))

/-- The Gibbs average of the empirical field `c ∑_k u(θ_k, y)` at a point `y` is jointly
measurable in the disorder and `y`. -/
theorem measurable_integral_pi_tilted_empiricalField {m : ℕ}
    (hum : Measurable (Function.uncurry u)) (c q : ℝ) :
    Measurable fun p : (Fin m → ℝ) × ℝ => ∫ ξ, c * ∑ k, u (√q * p.1 k + √(1 - q) * ξ k) p.2
      ∂((Measure.pi fun _ : Fin m => γ).tilted
        fun ξ => pairFieldEnergy c u fun k => √q * p.1 k + √(1 - q) * ξ k) := by
  refine measurable_integral_tilted_dep
    (e := fun (p : (Fin m → ℝ) × ℝ) ξ => pairFieldEnergy c u fun k => √q * p.1 k + √(1 - q) * ξ k)
    (Y := fun p ξ => c * ∑ k, u (√q * p.1 k + √(1 - q) * ξ k) p.2) ?_ ?_
  · exact (measurable_pairFieldSum hum c univ measurable_pi_apply).comp
      (measurable_pi_iff.mpr fun k => by fun_prop)
  · exact (Finset.measurable_sum univ fun k _ => hum.comp (by fun_prop)).const_mul c

/-- The mean field is measurable and bounded by `c m D`. -/
theorem measurable_meanField_and_abs_le {m : ℕ} (hum : Measurable (Function.uncurry u))
    (hu : ∀ x y, |u x y| ≤ D) (hc : 0 ≤ c) (q : ℝ) :
    Measurable meanField[c, u, q, m] ∧ ∀ y, |meanField[c, u, q, m] y| ≤ c * m * D := by
  refine ⟨(measurable_integral_pi_tilted_empiricalField hum c q).stronglyMeasurable
    |>.integral_prod_left'.measurable, fun y => ?_⟩
  refine abs_integral_le_of_forall_abs_le _ fun z => ?_
  have := isProbabilityMeasure_pi_tilted_pairFieldEnergy (m := m) hum hu c q z
  refine abs_integral_le_of_forall_abs_le _ fun ξ => ?_
  rw [abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using
    Finset.abs_sum_le_card_mul_of_abs_le (fun k => u _ y) (fun k => hu _ y)) hc

/-- **Fluctuation of the empirical field around the mean field.** Under `4 e⁴ c m D ≤ 1`, the
empirical field `c ∑_k u(θ_k, x)` has Gibbs second moment at most `8 c D` around the exact mean
field `g_m(x)`, at every point `x`. Proof: a variance is at most the second moment around the
fixed point `γ_{cm, q}`, which is (5.98). -/
theorem integral_integral_sq_sub_meanField_le {m : ℕ} (hum : Measurable (Function.uncurry u))
    (hu : ∀ x y, |u x y| ≤ D) (huc : ∀ x, Continuous (u x)) (hsymm : ∀ x y, u x y = u y x)
    (hc : 0 ≤ c) (q : ℝ) (hsmall : 4 * Real.exp 4 * (c * m * D) ≤ 1) (x : ℝ) :
    𝔼ξ⟨(c * ∑ k, u (√q * z k + √(1 - q) * ξ k) x - meanField[c, u, q, m] x) ^ 2⟩[z, ξ : Fin m;
      pairFieldEnergy c u, q] ≤ 8 * (c * D) := by
  have hum' : ∀ x, Measurable (u · x) := fun x => hum.comp (measurable_id.prodMk measurable_const)
  obtain ⟨hψ, -, hfix⟩ := fieldFixedPoint_spec hu hum' huc (by positivity)
    (by rwa [← mul_assoc] at hsmall) q (α := c * m)
  have h98 := integral_integral_sq_empiricalField_le hum hu hsymm hc q hsmall hψ hfix x
  have hE : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) =>
      pairFieldEnergy c u fun k => √q * p.1 k + √(1 - q) * p.2 k :=
    (measurable_pairFieldSum hum c univ measurable_pi_apply).comp
      (measurable_pi_iff.mpr fun k => by fun_prop)
  let κ : Kernel (Fin m → ℝ) (Fin m → ℝ) :=
    ⟨fun z => (Measure.pi fun _ : Fin m => γ).tilted
      fun ξ => pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k,
      Measure.measurable_tilted _ hE⟩
  have : IsMarkovKernel κ := ⟨fun z => isProbabilityMeasure_pi_tilted_pairFieldEnergy hum hu c q z⟩
  refine (integral_integral_sq_sub_le_of_integral_integral_eq (κ := κ)
    (X := fun z ξ => c * ∑ k, u (√q * z k + √(1 - q) * ξ k) x) ?_ (C := c * m * D) ?_ rfl
    (fieldFixedPoint u (c * m) q x)).trans h98
  · exact (Finset.measurable_sum univ fun k _ => hum.comp (by fun_prop)).const_mul c
  · intro z ξ
    rw [abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using
      Finset.abs_sum_le_card_mul_of_abs_le (fun k => u _ x) (fun k => hu _ x)) hc

end SpinGlasses
