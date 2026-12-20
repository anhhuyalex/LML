/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Identifying a random variable as a function of another from test functions

`ae_eq_comp_of_forall_integral_mul_eq`: if `R, B` are bounded random variables, `a` is bounded
measurable, `𝔼[D(R) B] = 𝔼[D(R) a(R)]` for every bounded continuous `D`, and
`𝔼[B²] = 𝔼[a(R)²]`, then `B = a(R)` almost surely. The first condition says that `a(R)` is the
conditional mean of `B` given `R`; the second that `B` has no variance left around it.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction

namespace ProbabilityTheory

/-- **Conditional-mean identification in `L²`.** If `R, B` are bounded measurable random variables
on a probability space `(Ω, P)`, `a : ℝ → ℝ` is bounded measurable, `𝔼[D(R) B] = 𝔼[D(R) a(R)]` for
every bounded continuous `D : ℝ →ᵇ ℝ`, and `𝔼[B²] = 𝔼[a(R)²]`, then `B = a(R)` almost surely. -/
theorem ae_eq_comp_of_forall_integral_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R B : Ω → ℝ} (hRm : Measurable R) (hBm : Measurable B)
    {a : ℝ → ℝ} (ham : Measurable a) {M : ℝ} (hM0 : 0 ≤ M) (hB : ∀ ω, |B ω| ≤ M)
    (ha : ∀ r, |a r| ≤ M)
    (hmul : ∀ D : ℝ →ᵇ ℝ, ∫ ω, D (R ω) * B ω ∂P = ∫ ω, D (R ω) * a (R ω) ∂P)
    (hsq : ∫ ω, B ω ^ 2 ∂P = ∫ ω, a (R ω) ^ 2 ∂P) :
    B =ᵐ[P] fun ω => a (R ω) := by
  -- Split `B` and `a` into nonnegative parts `B + M ≥ 0` and `a + M ≥ 0` to compare finite measures
  let μ₁ : Measure ℝ := (P.withDensity fun ω => ENNReal.ofReal (B ω + M)).map R
  let μ₂ : Measure ℝ := (P.withDensity fun ω => ENNReal.ofReal (a (R ω) + M)).map R
  have hBm' : ∀ ω, 0 ≤ B ω + M := fun ω => by linarith [(abs_le.1 (hB ω)).1]
  have ham' : ∀ ω, 0 ≤ a (R ω) + M := fun ω => by linarith [(abs_le.1 (ha (R ω))).1]
  have hμ₁_fin : IsFiniteMeasure μ₁ := ⟨by
    rw [Measure.map_apply hRm MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ ω, ENNReal.ofReal (B ω + M) ∂P
        ≤ ∫⁻ _ω, ENNReal.ofReal (2 * M) ∂P := lintegral_mono fun ω =>
          ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hB ω)).2])
      _ < ∞ := by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have hμ₂_fin : IsFiniteMeasure μ₂ := ⟨by
    rw [Measure.map_apply hRm MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ ω, ENNReal.ofReal (a (R ω) + M) ∂P
        ≤ ∫⁻ _ω, ENNReal.ofReal (2 * M) ∂P := lintegral_mono fun ω =>
          ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (ha (R ω))).2])
      _ < ∞ := by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have hint_wd : ∀ {g f : Ω → ℝ}, Measurable g → Measurable f → (∀ ω, 0 ≤ f ω) →
      ∫ ω, g ω ∂(P.withDensity fun ω => ENNReal.ofReal (f ω)) = ∫ ω, g ω * f ω ∂P :=
    fun {g f} _ hfm hf0 => by
      have h := integral_withDensity_eq_integral_toReal_smul (μ := P)
        (f := fun ω => ENNReal.ofReal (f ω)) (g := g)
        (ENNReal.measurable_ofReal.comp hfm) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
      rw [h]
      exact integral_congr_ae (ae_of_all _ fun ω => by
        simp [ENNReal.toReal_ofReal (hf0 ω), mul_comm])
  have hμ_eq : μ₁ = μ₂ := ext_of_forall_integral_eq_of_IsFiniteMeasure fun D => by
    have hD_i : Integrable (fun ω => D (R ω)) P :=
      .of_bound (D.continuous.measurable.comp hRm).aestronglyMeasurable ‖D‖
        (ae_of_all _ fun ω => D.norm_coe_le_norm _)
    have hDB : Integrable (fun ω => D (R ω) * B ω) P :=
      .of_bound ((D.continuous.measurable.comp hRm).mul hBm).aestronglyMeasurable (‖D‖ * M)
        (ae_of_all _ fun ω => by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul (D.norm_coe_le_norm _) (hB ω)
            (abs_nonneg _) (norm_nonneg _))
    have hDa : Integrable (fun ω => D (R ω) * a (R ω)) P :=
      .of_bound ((D.continuous.measurable.comp hRm).mul (ham.comp hRm)).aestronglyMeasurable
        (‖D‖ * M) (ae_of_all _ fun ω => by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul (D.norm_coe_le_norm _) (ha _)
            (abs_nonneg _) (norm_nonneg _))
    have h1 : ∫ r, D r ∂μ₁ = ∫ ω, D (R ω) * (B ω + M) ∂P := by
      rw [integral_map hRm.aemeasurable D.continuous.aestronglyMeasurable]
      exact hint_wd (D.continuous.measurable.comp hRm) (hBm.add_const M) hBm'
    have h2 : ∫ r, D r ∂μ₂ = ∫ ω, D (R ω) * (a (R ω) + M) ∂P := by
      rw [integral_map hRm.aemeasurable D.continuous.aestronglyMeasurable]
      exact hint_wd (D.continuous.measurable.comp hRm) ((ham.comp hRm).add_const M) ham'
    rw [h1, h2]
    simp_rw [mul_add]
    rw [integral_add hDB (hD_i.mul_const M), integral_add hDa (hD_i.mul_const M), hmul D]
  -- Evaluate both equal measures on the bounded measurable function `a`
  have ha_cross : ∫ ω, a (R ω) * B ω ∂P = ∫ ω, a (R ω) ^ 2 ∂P := by
    have h1 : ∫ r, a r ∂μ₁ = ∫ ω, a (R ω) * (B ω + M) ∂P := by
      rw [integral_map hRm.aemeasurable ham.aestronglyMeasurable]
      exact hint_wd (ham.comp hRm) (hBm.add_const M) hBm'
    have h2 : ∫ r, a r ∂μ₂ = ∫ ω, a (R ω) * (a (R ω) + M) ∂P := by
      rw [integral_map hRm.aemeasurable ham.aestronglyMeasurable]
      exact hint_wd (ham.comp hRm) ((ham.comp hRm).add_const M) ham'
    have heq : ∫ ω, a (R ω) * (B ω + M) ∂P = ∫ ω, a (R ω) * (a (R ω) + M) ∂P := by
      rw [← h1, hμ_eq, h2]
    have ha_i : Integrable (fun ω => a (R ω)) P :=
      .of_bound (ham.comp hRm).aestronglyMeasurable M (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact ha _)
    have haB : Integrable (fun ω => a (R ω) * B ω) P :=
      .of_bound ((ham.comp hRm).mul hBm).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (ha _) (hB _) (abs_nonneg _) hM0)
    have ha2 : Integrable (fun ω => a (R ω) ^ 2) P :=
      .of_bound ((ham.comp hRm).pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow, sq, sq]
        exact mul_le_mul (ha _) (ha _) (abs_nonneg _) hM0)
    simp_rw [mul_add] at heq
    rw [integral_add haB (ha_i.mul_const M), integral_add (by simpa only [sq] using ha2)
      (ha_i.mul_const M)] at heq
    simpa only [sq] using add_right_cancel heq
  -- Conclude `∫ (B - a(R))^2 = 0`
  have hB2 : Integrable (fun ω => B ω ^ 2) P :=
    .of_bound (hBm.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_pow, sq, sq]
      exact mul_le_mul (hB _) (hB _) (abs_nonneg _) hM0)
  have ha2 : Integrable (fun ω => a (R ω) ^ 2) P :=
    .of_bound ((ham.comp hRm).pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_pow, sq, sq]
      exact mul_le_mul (ha _) (ha _) (abs_nonneg _) hM0)
  have haB : Integrable (fun ω => a (R ω) * B ω) P :=
    .of_bound ((ham.comp hRm).mul hBm).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (ha _) (hB _) (abs_nonneg _) hM0)
  have hdiff_i : Integrable (fun ω => (B ω - a (R ω)) ^ 2) P :=
    ((hB2.sub (haB.const_mul 2)).add ha2).congr (ae_of_all _ fun ω => by
      simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hzero : ∫ ω, (B ω - a (R ω)) ^ 2 ∂P = 0 := by
    have : (fun ω => (B ω - a (R ω)) ^ 2) =
        fun ω => (B ω ^ 2 - 2 * (a (R ω) * B ω)) + a (R ω) ^ 2 :=
      funext fun ω => by ring
    rw [this, integral_add (f := fun ω => B ω ^ 2 - 2 * (a (R ω) * B ω)) (g := fun ω => a (R ω) ^ 2)
        (hB2.sub (haB.const_mul 2)) ha2,
      integral_sub (f := fun ω => B ω ^ 2) (g := fun ω => 2 * (a (R ω) * B ω))
        hB2 (haB.const_mul 2),
      integral_const_mul, hsq, ha_cross]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hdiff_i).1 hzero
  exact hae.mono fun ω hω => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)

end ProbabilityTheory
