/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MillsRatioAsymptotics
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintConfinement

public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.CriticalDensity

/-!
# The Gardner formula on the sphere

For a load `α` and a threshold `τ`, the Gardner formula is the infimum over `0 ≤ q < 1` of

`α 𝔼 log P_ξ (√q z + √(1 - q) ξ ≥ τ) + q / (2 (1 - q)) + log (1 - q) / 2`,

where `z` and `ξ` are independent standard Gaussian variables. For `τ ≥ 0` and `α` less than the
critical density the infimum is attained at a critical point, and the formula is the value of the
replica-symmetric functional of the hard constraint with confinement `κ` at a critical point of
squared radius one, plus `κ`. The formula decreases with `α` and tends to `-∞` when `α` increases
to the critical density.

For `α` at least the critical density the function of `q` is not bounded below, and the value in
Lean of the infimum has no meaning.

## Main declarations

* `SpinGlasses.gardnerFormula`: the formula.
* `SpinGlasses.gardnerFormula_eq_of_critical`: its value at a critical point.
* `SpinGlasses.exists_confinement_critical_iff_lt_gardnerCriticalDensity`: the range of the critical
  squared radius when the confinement varies.
* `SpinGlasses.existsUnique_confinement_critical_of_lt_gardnerCriticalDensity`: the confinement
  whose critical squared radius is one.
* `SpinGlasses.isLeast_gardnerFormula`: the infimum is a minimum.
* `SpinGlasses.gardnerFormula_antitoneOn`: monotonicity in the load.
* `SpinGlasses.gardnerFormula_le`: an explicit upper bound.
* `SpinGlasses.exists_gardnerFormula_le_neg`: the formula tends to `-∞` at the critical density.

## References

* E. Gardner, *The space of interactions in neural network models*, J. Phys. A 21 (1988), 257-270.
* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422, (1.7).
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, (8.77) and
  Lemma 8.4.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SpinGlasses

/-- **The Gardner formula on the sphere** (Gardner; Shcherbina and Tirozzi, (1.7); Talagrand,
(8.77)): the infimum over `0 ≤ q < 1` of
`α 𝔼 log P_ξ (√q z + √(1 - q) ξ ≥ τ) + q / (2 (1 - q)) + log (1 - q) / 2`. -/
noncomputable def gardnerFormula (α τ : ℝ) : ℝ :=
  sInf ((fun q => α * ∫ z, Real.log ((gaussianReal 0 1).real
      (Ici ((τ - Real.sqrt q * z) / Real.sqrt (1 - q)))) ∂(gaussianReal 0 1) +
    q / (2 * (1 - q)) + Real.log (1 - q) / 2) '' Ico 0 1)

/-- The defining formula, for rewriting. -/
theorem gardnerFormula_def (α τ : ℝ) :
    gardnerFormula α τ = sInf ((fun q => α * ∫ z, Real.log ((gaussianReal 0 1).real
      (Ici ((τ - Real.sqrt q * z) / Real.sqrt (1 - q)))) ∂(gaussianReal 0 1) +
        q / (2 * (1 - q)) + Real.log (1 - q) / 2) '' Ico 0 1) := rfl

/-- The formula is the infimum of the replica-symmetric functional of the hard constraint at
squared radius one, plus the confinement. -/
theorem gardnerFormula_eq_sInf (α κ τ : ℝ) :
    gardnerFormula α τ =
      sInf ((fun q => shcherbinaTirozziHardFunctional α κ 0 τ q 1 + κ) '' Ico 0 1) := by
  rw [gardnerFormula_def]
  congr 1
  refine image_congr fun q _ => ?_
  rw [shcherbinaTirozziHardFunctional_def]
  ring

/-- **The Gardner formula at a critical point.** If `q` is a critical overlap of the functional
of the hard constraint with confinement `κ`, without external field, at squared radius one, then
the formula is the value of the functional at `(q, 1)` plus `κ`. -/
theorem gardnerFormula_eq_of_critical {α κ τ q : ℝ} (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hq : 0 ≤ q)
    (hq1 : q < 1)
    (hc : HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ 0 τ q 1) 0 (Ici 0) q) :
    gardnerFormula α τ = shcherbinaTirozziHardFunctional α κ 0 τ q 1 + κ := by
  rw [gardnerFormula_eq_sInf α κ τ]
  refine IsLeast.csInf_eq ⟨mem_image_of_mem _ ⟨hq, hq1⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact add_le_add
    (shcherbinaTirozziHardFunctional_le_of_hasDerivWithinAt_overlap_zero hα hτ hq hq1 hc hp.1 hp.2)
    le_rfl

/-- **The range of the critical squared radius** (Talagrand, Proposition 8.4.6). For `ρ > 0`, some
confinement `κ > 0` has a critical point of squared radius `ρ` exactly when `α < α(τ / √ρ)`. -/
theorem exists_confinement_critical_iff_lt_gardnerCriticalDensity {α τ ρ : ℝ} (hα : 0 ≤ α)
    (hτ : 0 ≤ τ) (hρ : 0 < ρ) :
    (∃ κ q : ℝ, 0 < κ ∧ 0 ≤ q ∧ q < ρ ∧
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ 0 τ q ρ) 0 (Ici 0) q ∧
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ 0 τ q ρ) 0 ρ) ↔
      α < gardnerCriticalDensity (τ / Real.sqrt ρ) := by
  refine ⟨fun ⟨κ, q, _, hq, hqρ, hcq, _⟩ => lt_gardnerCriticalDensity_of_critical hα hτ hq hqρ hcq,
    fun h => ?_⟩
  obtain ⟨κ₁, h1⟩ := exists_confinement_critical_of_lt_gardnerCriticalDensity hτ hρ h
  obtain ⟨κ, q, hκ, -, h2⟩ := h1 α hα le_rfl
  exact ⟨κ, q, (by positivity : (0 : ℝ) < 1 / (2 * ρ)).trans_le hκ, h2⟩

/-- **There is exactly one confinement with a critical point of squared radius one** (Talagrand,
Lemma 8.4.7), when the load is less than the critical density. -/
theorem existsUnique_confinement_critical_of_lt_gardnerCriticalDensity {α τ : ℝ} (hα : 0 ≤ α)
    (hτ : 0 ≤ τ) (hαc : α < gardnerCriticalDensity τ) :
    ∃! κ : ℝ, 0 < κ ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ 0 τ q 1) 0 (Ici 0) q ∧
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ 0 τ q ρ) 0 1 := by
  obtain ⟨κ, q, hκ, hq, hq1, hcq, hcρ⟩ :=
    (exists_confinement_critical_iff_lt_gardnerCriticalDensity hα hτ one_pos).2 (by simpa using hαc)
  refine ⟨κ, ⟨hκ, q, hq, hq1, hcq, hcρ⟩, ?_⟩
  rintro κ' ⟨-, q', hq', hq1', hcq', hcρ'⟩
  rcases lt_trichotomy κ' κ with h | h | h
  · exact ((shcherbinaTirozziHardFunctional_critical_radius_strictAnti hα hτ h hq' hq1' hq hq1
      hcq' hcρ' hcq hcρ).ne rfl).elim
  · exact h
  · exact ((shcherbinaTirozziHardFunctional_critical_radius_strictAnti hα hτ h hq hq1 hq' hq1'
      hcq hcρ hcq' hcρ').ne rfl).elim

/-- **The infimum in the Gardner formula is attained** when the load is less than the critical
density. -/
theorem isLeast_gardnerFormula {α τ : ℝ} (hα : 0 ≤ α) (hτ : 0 ≤ τ)
    (hαc : α < gardnerCriticalDensity τ) :
    IsLeast ((fun q => α * ∫ z, Real.log ((gaussianReal 0 1).real
        (Ici ((τ - Real.sqrt q * z) / Real.sqrt (1 - q)))) ∂(gaussianReal 0 1) +
      q / (2 * (1 - q)) + Real.log (1 - q) / 2) '' Ico 0 1) (gardnerFormula α τ) := by
  obtain ⟨κ₁, h⟩ := exists_confinement_critical_of_lt_gardnerCriticalDensity hτ one_pos
    (by simpa using hαc)
  obtain ⟨κ, q, -, -, hq, hq1, hcq, -⟩ := h α hα le_rfl
  have he (p : ℝ) : α * (∫ z, Real.log ((gaussianReal 0 1).real
        (Ici ((τ - Real.sqrt p * z) / Real.sqrt (1 - p)))) ∂(gaussianReal 0 1)) +
      p / (2 * (1 - p)) + Real.log (1 - p) / 2 =
      shcherbinaTirozziHardFunctional α κ 0 τ p 1 + κ := by
    rw [shcherbinaTirozziHardFunctional_def]
    ring
  simp only [he, gardnerFormula_eq_of_critical hα hτ hq hq1 hcq]
  refine ⟨mem_image_of_mem _ ⟨hq, hq1⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact add_le_add
    (shcherbinaTirozziHardFunctional_le_of_hasDerivWithinAt_overlap_zero hα hτ hq hq1 hcq hp.1 hp.2)
    le_rfl

/-- The Gardner formula decreases with the load, for loads less than the critical density. -/
theorem gardnerFormula_antitoneOn {τ : ℝ} (hτ : 0 ≤ τ) :
    AntitoneOn (fun α => gardnerFormula α τ) (Ico 0 (gardnerCriticalDensity τ)) := by
  intro α hα β hβ hαβ
  obtain ⟨⟨q, hq, hqeq⟩, -⟩ := isLeast_gardnerFormula hα.1 hτ hα.2
  refine ((isLeast_gardnerFormula hβ.1 hτ hβ.2).2 (mem_image_of_mem _ hq)).trans ?_
  refine le_of_le_of_eq ?_ hqeq
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact mul_le_mul_of_nonpos_right hαβ (integral_nonpos fun z =>
    Real.log_nonpos measureReal_nonneg measureReal_le_one)

/-- The logarithm of a Gaussian tail with an affine argument is integrable. -/
private theorem integrable_log_gaussianTail (a b : ℝ) :
    Integrable (fun z => Real.log ((gaussianReal 0 1).real (Ici (a + b * z))))
      (gaussianReal 0 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_log_measureReal_gaussianReal_Ici_le
  have hanti : Antitone fun v : ℝ => (gaussianReal 0 1).real (Ici v) := fun a b hab =>
    measureReal_mono (Ici_subset_Ici.2 hab)
  refine integrable_gaussianReal_of_norm_le_pow
    ((hanti.measurable.comp (by fun_prop)).log).aestronglyMeasurable
    (C := C * (1 + |a| + |b|) ^ 2) (k := 2) (ae_of_all _ fun z => (hC _).trans ?_)
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hC0
  have h1 : |a + b * z| ≤ |a| + |b| * |z| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
  have h2 : 0 ≤ |a| * |z| := by positivity
  linarith only [h1, h2, abs_nonneg z, abs_nonneg b]

/-- A pointwise bound for the logarithm of the Gaussian tail in the Gardner formula. -/
private theorem log_gaussianTail_le {τ q : ℝ} (hτ : 0 ≤ τ) (hq : 0 ≤ q) (hq1 : q < 1) (z : ℝ) :
    Real.log ((gaussianReal 0 1).real (Ici ((τ - Real.sqrt q * z) / Real.sqrt (1 - q)))) ≤
      -(q / (2 * (1 - q)) * max (τ - z) 0 ^ 2) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hs : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.2 h1q
  rcases le_total τ z with hz | hz
  · rw [max_eq_right (sub_nonpos.2 hz)]
    simpa using Real.log_nonpos measureReal_nonneg measureReal_le_one
  · have hsq : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq1.le
    have hv : Real.sqrt q * (τ - z) ≤ τ - Real.sqrt q * z := by
      nlinarith only [mul_le_mul_of_nonneg_right hsq hτ]
    have hv0 : 0 ≤ Real.sqrt q * (τ - z) := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 hz)
    have htail := measureReal_Ici_gaussianReal_le 1
      (div_nonneg (hv0.trans hv) hs.le : 0 ≤ (τ - Real.sqrt q * z) / Real.sqrt (1 - q))
    refine (Real.log_le_log (measureReal_gaussianReal_Ici_pos _) htail).trans ?_
    have h1 := pow_le_pow_left₀ hv0 hv 2
    rw [mul_pow, Real.sq_sqrt hq] at h1
    rw [Real.log_exp, max_eq_left (sub_nonneg.2 hz), div_pow, Real.sq_sqrt h1q.le, NNReal.coe_one,
      mul_one, neg_div, neg_le_neg_iff, div_mul_eq_mul_div, div_div, mul_comm (1 - q)]
    exact div_le_div_of_nonneg_right h1 (by positivity)

/-- The mean of the logarithm of the Gaussian tail in the Gardner formula is at most
`-q / (2 (1 - q) α(τ))`, where `α(τ)` is the critical density. -/
private theorem integral_log_gaussianTail_le {τ q : ℝ} (hτ : 0 ≤ τ) (hq : 0 ≤ q) (hq1 : q < 1) :
    ∫ z, Real.log ((gaussianReal 0 1).real (Ici ((τ - Real.sqrt q * z) / Real.sqrt (1 - q))))
      ∂(gaussianReal 0 1) ≤ -(q / (2 * (1 - q)) / gardnerCriticalDensity τ) := by
  have hlog : Integrable (fun z => Real.log ((gaussianReal 0 1).real
      (Ici ((τ - Real.sqrt q * z) / Real.sqrt (1 - q))))) (gaussianReal 0 1) :=
    (integrable_log_gaussianTail (τ / Real.sqrt (1 - q)) (-Real.sqrt q / Real.sqrt (1 - q))).congr
      (ae_of_all _ fun z => by
        simp only
        congr 3
        ring)
  have hmax : Integrable (fun z => max (τ - z) 0 ^ 2) (gaussianReal 0 1) := by
    by_contra h
    have h1 := integral_max_sub_zero_sq_eq τ
    rw [integral_undef h] at h1
    exact (integral_max_add_zero_sq_pos τ).ne h1
  refine (integral_mono (g := fun z => -(q / (2 * (1 - q)) * max (τ - z) 0 ^ 2)) hlog
    (hmax.const_mul _).neg (log_gaussianTail_le hτ hq hq1)).trans_eq ?_
  rw [integral_neg, integral_const_mul, integral_max_sub_zero_sq_eq, gardnerCriticalDensity_def,
    div_inv_eq_mul]

/-- **An explicit upper bound for the Gardner formula.** For `0 ≤ α < α(τ)` and `0 ≤ q < 1`, the
formula is at most `q / (2 (1 - q)) (1 - α / α(τ)) + log (1 - q) / 2`. -/
theorem gardnerFormula_le {α τ q : ℝ} (hα : 0 ≤ α) (hτ : 0 ≤ τ)
    (hαc : α < gardnerCriticalDensity τ) (hq : 0 ≤ q) (hq1 : q < 1) :
    gardnerFormula α τ ≤ q / (2 * (1 - q)) * (1 - α / gardnerCriticalDensity τ) +
      Real.log (1 - q) / 2 := by
  refine ((isLeast_gardnerFormula hα hτ hαc).2 (mem_image_of_mem _ ⟨hq, hq1⟩)).trans ?_
  have h := mul_le_mul_of_nonneg_left (integral_log_gaussianTail_le hτ hq hq1) hα
  have e : α * -(q / (2 * (1 - q)) / gardnerCriticalDensity τ) =
      q / (2 * (1 - q)) * (1 - α / gardnerCriticalDensity τ) - q / (2 * (1 - q)) := by ring
  linarith only [h, e]

/-- **The Gardner formula tends to `-∞` at the critical density** (Talagrand, Lemma 8.4.8). For
every `a` there is a load less than the critical density at which the formula is at most `-a`. By
`SpinGlasses.gardnerFormula_antitoneOn` this holds for all larger loads less than the critical
density. -/
theorem exists_gardnerFormula_le_neg {τ : ℝ} (hτ : 0 ≤ τ) (a : ℝ) :
    ∃ α ∈ Ico 0 (gardnerCriticalDensity τ), gardnerFormula α τ ≤ -a := by
  set c := gardnerCriticalDensity τ with hc
  have hc0 : 0 < c := gardnerCriticalDensity_pos τ
  set b : ℝ := |a| + 1 with hb
  have hb0 : 0 < b := by positivity
  set q : ℝ := 1 - Real.exp (-(2 * b)) with hq
  have hq1 : q < 1 := sub_lt_self 1 (Real.exp_pos _)
  have hq0 : 0 ≤ q := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith only [hb0]))
  set B : ℝ := q / (2 * (1 - q)) with hB
  have hB0 : 0 ≤ B := div_nonneg hq0 (by linarith only [hq1])
  have hα : c * (1 - 1 / (B + 1)) ∈ Ico 0 c := by
    have h1 : 0 < 1 / (B + 1) := by positivity
    have h2 : 1 / (B + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hB0])
    exact ⟨mul_nonneg hc0.le (sub_nonneg.2 h2),
      mul_lt_of_lt_one_right hc0 (by linarith only [h1])⟩
  refine ⟨_, hα, (gardnerFormula_le hα.1 hτ hα.2 hq0 hq1).trans ?_⟩
  have e1 : 1 - c * (1 - 1 / (B + 1)) / c = 1 / (B + 1) := by field_simp; ring
  have e2 : B * (1 / (B + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith only
  have e3 : Real.log (1 - q) = -(2 * b) := by rw [hq, sub_sub_cancel, Real.log_exp]
  rw [← hc, ← hB, e1, e3]
  linarith only [e2, le_abs_self a, hb]

end SpinGlasses
