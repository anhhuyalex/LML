/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionRemovedTerm

/-!
# Second-order expansions of a bounded exponential tilt

For a probability measure `μ` and a bounded energy `|A| ≤ a`, the log-partition function and the
tilted average of a bounded observable are, up to errors of order `∫ A² dμ`, linear in `A`:

* `MeasureTheory.integral_le_log_integral_exp`: Jensen, `∫ A ≤ log ∫ e^A`;
* `MeasureTheory.abs_log_integral_exp_sub_integral_le`:
  `|log ∫ e^A dμ - ∫ A dμ| ≤ (e^a / 2) ∫ A² dμ`;
* `MeasureTheory.abs_integral_tilted_sub_sub_covariance_le`: for `|f| ≤ B`,
  `|⟨f⟩_A - ⟨f⟩ - (⟨fA⟩ - ⟨f⟩⟨A⟩)| ≤ 3 e^{2a} B ∫ A² dμ`, where `⟨·⟩_A` is the average under
  `μ.tilted A`.

These are the model-free inputs of the first-moment (rather than second-moment) cavity
estimates: when the first-order term `∫ A` or the covariance vanishes after an average over the
disorder, the remainder is quadratic in `A`. This is how Talagrand's `K/√N` in (5.100) improves to
`K/N` (Exercise 5.5.9).
-/

@[expose] public section

open MeasureTheory

namespace Real

/-- `|exp t - 1| ≤ |t| exp |t|`. -/
theorem abs_exp_sub_one_le_abs_mul_exp_abs (t : ℝ) : |exp t - 1| ≤ |t| * exp |t| := by
  rcases le_total 0 t with ht | ht
  · have h1 : 1 ≤ exp t := one_le_exp ht
    have h2 : 1 - t ≤ exp (-t) := by linarith [add_one_le_exp (-t)]
    have h3 : (1 - t) * exp t ≤ 1 := by
      calc (1 - t) * exp t ≤ exp (-t) * exp t := by gcongr
        _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg ht]
    linarith
  · have h1 : exp t ≤ 1 := exp_le_one_iff.2 ht
    have h2 : 1 ≤ exp (-t) := one_le_exp (by linarith)
    rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos ht]
    nlinarith [add_one_le_exp t]

end Real

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {A : α → ℝ}
  {a : ℝ}

/-- A bounded measurable energy is integrable, and so are its exponential and its square. -/
private theorem integrable_of_abs_le (hA : AEMeasurable A μ) (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    Integrable A μ ∧ Integrable (fun x => Real.exp (A x)) μ ∧ Integrable (fun x => A x ^ 2) μ :=
  ⟨Integrable.of_bound hA.aestronglyMeasurable a (by simpa using hAb),
    integrable_exp_of_ae_le hA (hAb.mono fun _ hx => (le_abs_self _).trans hx),
    Integrable.of_bound (hA.pow_const 2).aestronglyMeasurable (a ^ 2) (hAb.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2)⟩

/-- **Jensen for the log-partition function.** `∫ A dμ ≤ log ∫ e^A dμ` for a bounded energy
under a probability measure. -/
theorem integral_le_log_integral_exp (hA : AEMeasurable A μ) (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    ∫ x, A x ∂μ ≤ Real.log (∫ x, Real.exp (A x) ∂μ) := by
  obtain ⟨hAi, hEi, -⟩ := integrable_of_abs_le hA hAb
  set m := ∫ x, A x ∂μ
  have hAm : Integrable (fun x => A x - m) μ := hAi.sub (integrable_const m)
  have h1 : ∫ x, (1 + (A x - m)) ∂μ = 1 := by
    rw [integral_add (integrable_const 1) hAm, integral_sub hAi (integrable_const m)]
    simp [m]
  have hle : ∫ x, Real.exp m * (1 + (A x - m)) ∂μ ≤ ∫ x, Real.exp (A x) ∂μ := by
    refine integral_mono (((integrable_const 1).add hAm).const_mul _) hEi fun x => ?_
    have h := Real.add_one_le_exp (A x - m)
    calc Real.exp m * (1 + (A x - m)) ≤ Real.exp m * Real.exp (A x - m) := by
          gcongr
          linarith
      _ = Real.exp (A x) := by rw [← Real.exp_add, add_sub_cancel]
  rw [integral_const_mul, h1, mul_one] at hle
  exact (Real.le_log_iff_exp_le (integral_exp_pos hEi)).2 hle

/-- **Second-order expansion of the log-partition function.** For a probability measure and an
energy with `|A| ≤ a`, `0 ≤ log ∫ e^A dμ - ∫ A dμ ≤ (e^a / 2) ∫ A² dμ`; here the two-sided form. -/
theorem abs_log_integral_exp_sub_integral_le (hA : AEMeasurable A μ)
    (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    |Real.log (∫ x, Real.exp (A x) ∂μ) - ∫ x, A x ∂μ| ≤
      Real.exp a / 2 * ∫ x, A x ^ 2 ∂μ := by
  obtain ⟨hAi, hEi, hA2⟩ := integrable_of_abs_le hA hAb
  rw [abs_of_nonneg (sub_nonneg.2 (integral_le_log_integral_exp hA hAb))]
  have hR : ∫ x, (Real.exp (A x) - 1 - A x) ∂μ ≤ ∫ x, Real.exp a / 2 * A x ^ 2 ∂μ := by
    refine integral_mono_ae ((hEi.sub (integrable_const 1)).sub hAi) (hA2.const_mul _) ?_
    filter_upwards [hAb] with x hx
    have h := Real.exp_le_one_add_add_sq_div_two_mul_exp_abs (A x)
    have h' : Real.exp |A x| ≤ Real.exp a := Real.exp_le_exp.2 hx
    nlinarith [sq_nonneg (A x)]
  have hE1 : Integrable (fun x => Real.exp (A x) - 1) μ := hEi.sub (integrable_const 1)
  rw [integral_sub hE1 hAi, integral_sub hEi (integrable_const 1),
    integral_const_mul] at hR
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hR
  have hlog := Real.log_le_sub_one_of_pos (integral_exp_pos hEi)
  linarith

/-- **Second-order expansion of a tilted average.** For a probability measure `μ`, an energy with
`|A| ≤ a` and an observable with `|f| ≤ B`, the average of `f` under `μ.tilted A` is the average
under `μ` plus the covariance of `f` and `A`, up to `3 e^{2a} B ∫ A² dμ`. Proof: with
`Z = ∫ e^A` and `R = e^A - 1 - A`, `⟨f⟩_A - ⟨f⟩ = (Cov + ∫ (f - ⟨f⟩) R) / Z`, so the error is
`Cov (1 - Z)/Z + ∫ (f - ⟨f⟩) R / Z`; both terms are bounded with `|Cov| ≤ 2B ∫|A|`,
`|1 - Z| ≤ e^a ∫ |A|`, `0 ≤ R ≤ (e^a/2) A²`, `Z ≥ e^{-a}` and `(∫ |A|)² ≤ ∫ A²`. -/
theorem abs_integral_tilted_sub_sub_covariance_le {f : α → ℝ} {B : ℝ}
    (hf : AEStronglyMeasurable f μ) (hfb : ∀ᵐ x ∂μ, |f x| ≤ B) (hA : AEMeasurable A μ)
    (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    |∫ x, f x ∂(μ.tilted A) - ∫ x, f x ∂μ -
        ((∫ x, f x * A x ∂μ) - (∫ x, f x ∂μ) * ∫ x, A x ∂μ)| ≤
      3 * Real.exp (2 * a) * B * ∫ x, A x ^ 2 ∂μ := by
  obtain ⟨hAi, hEi, hA2⟩ := integrable_of_abs_le hA hAb
  have hfi : Integrable f μ := Integrable.of_bound hf B (by simpa using hfb)
  have hB : 0 ≤ B := by
    obtain ⟨x, hx⟩ := hfb.exists
    exact (abs_nonneg _).trans hx
  have ha : 0 ≤ a := by
    obtain ⟨x, hx⟩ := hAb.exists
    exact (abs_nonneg _).trans hx
  set mf := ∫ x, f x ∂μ with hmf
  set Z := ∫ x, Real.exp (A x) ∂μ with hZ
  set cov := (∫ x, f x * A x ∂μ) - mf * ∫ x, A x ∂μ with hcov
  set R : α → ℝ := fun x => Real.exp (A x) - 1 - A x with hRdef
  have hRi : Integrable R μ := (hEi.sub (integrable_const 1)).sub hAi
  have hfmf : ∀ᵐ x ∂μ, |f x - mf| ≤ 2 * B := by
    have hmfB : |mf| ≤ B := by
      rw [hmf]
      exact (abs_integral_le_integral_abs).trans (by
        simpa using integral_mono_ae hfi.abs (integrable_const B) hfb)
    filter_upwards [hfb] with x hx
    exact (abs_sub _ _).trans (by linarith)
  have hR0 : ∀ x, 0 ≤ R x := fun x => by
    simp only [hRdef]
    linarith [Real.add_one_le_exp (A x)]
  have hRle : ∀ᵐ x ∂μ, R x ≤ Real.exp a / 2 * A x ^ 2 := by
    filter_upwards [hAb] with x hx
    have h := Real.exp_le_one_add_add_sq_div_two_mul_exp_abs (A x)
    have h' : Real.exp |A x| ≤ Real.exp a := Real.exp_le_exp.2 hx
    simp only [hRdef]
    nlinarith [sq_nonneg (A x)]
  have hfmfi : Integrable (fun x => f x - mf) μ := hfi.sub (integrable_const mf)
  have hfmfR : Integrable (fun x => (f x - mf) * R x) μ :=
    Integrable.of_bound (hfmfi.aestronglyMeasurable.mul hRi.aestronglyMeasurable)
      (2 * B * (Real.exp a / 2 * a ^ 2)) (by
        filter_upwards [hfmf, hRle, hAb] with x h1 h2 h3
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hR0 x)]
        have h4 : A x ^ 2 ≤ a ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
        exact mul_le_mul h1 (h2.trans (by gcongr)) (hR0 x) (by positivity))
  have hfA : Integrable (fun x => f x * A x) μ :=
    Integrable.of_bound (hf.mul hA.aestronglyMeasurable) (B * a) (by
      filter_upwards [hfb, hAb] with x h1 h2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) hB)
  have hfE : Integrable (fun x => f x * Real.exp (A x)) μ :=
    Integrable.of_bound (hf.mul hEi.aestronglyMeasurable) (B * Real.exp a) (by
      filter_upwards [hfb, hAb] with x h1 h2
      rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
      exact mul_le_mul h1 (Real.exp_le_exp.2 ((le_abs_self _).trans h2)) (Real.exp_pos _).le hB)
  -- the key identity `∫ f e^A = mf Z + cov + ∫ (f - mf) R`
  have hkey : ∫ x, f x * Real.exp (A x) ∂μ = mf * Z + cov + ∫ x, (f x - mf) * R x ∂μ := by
    have hpt : ∀ x, f x * Real.exp (A x) = mf * Real.exp (A x) + (f x - mf) +
        (f x * A x - mf * A x) + (f x - mf) * R x := fun x => by
      simp only [hRdef]; ring
    simp_rw [hpt]
    have i1 : Integrable (fun x => mf * Real.exp (A x)) μ := hEi.const_mul mf
    have i2 : Integrable (fun x => mf * Real.exp (A x) + (f x - mf)) μ := i1.add hfmfi
    have i3 : Integrable (fun x => f x * A x - mf * A x) μ := hfA.sub (hAi.const_mul mf)
    have i4 : Integrable (fun x => mf * Real.exp (A x) + (f x - mf) + (f x * A x - mf * A x))
      μ := i2.add i3
    rw [integral_add i4 hfmfR, integral_add i2 i3, integral_add i1 hfmfi,
      integral_sub hfA (hAi.const_mul mf),
      integral_sub hfi (integrable_const mf), integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, ← hmf, sub_self, add_zero,
      hcov]
    rfl
  -- lower bound on `Z`
  have hZlow : Real.exp (-a) ≤ Z := by
    have h := integral_mono_ae (integrable_const (Real.exp (-a))) hEi (by
      filter_upwards [hAb] with x hx
      exact Real.exp_le_exp.2 (by linarith [neg_abs_le (A x)]))
    simpa using h
  have hZpos : 0 < Z := (Real.exp_pos _).trans_le hZlow
  have hZinv : Z⁻¹ ≤ Real.exp a := by
    rw [inv_le_comm₀ hZpos (Real.exp_pos _), ← Real.exp_neg]
    exact hZlow
  -- the integral of `|A|`
  set I := ∫ x, |A x| ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => abs_nonneg _
  have hI2 : I ^ 2 ≤ ∫ x, A x ^ 2 ∂μ :=
    sq_integral_abs_le_integral_sq ((memLp_two_iff_integrable_sq hA.aestronglyMeasurable).2 hA2)
  have hcovb : |cov| ≤ 2 * B * I := by
    have e : cov = ∫ x, (f x - mf) * A x ∂μ := by
      simp_rw [sub_mul]
      rw [integral_sub hfA (hAi.const_mul mf), integral_const_mul]
    rw [e, hI, ← integral_const_mul]
    have hi0 : Integrable (fun x => f x * A x - mf * A x) μ := hfA.sub (hAi.const_mul mf)
    have hi : Integrable (fun x => (f x - mf) * A x) μ := by
      simpa only [sub_mul] using hi0
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae hi.abs
      (hAi.abs.const_mul _) ?_)
    filter_upwards [hfmf] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h1Z : |1 - Z| ≤ Real.exp a * I := by
    have e : 1 - Z = -∫ x, (Real.exp (A x) - 1) ∂μ := by
      rw [integral_sub hEi (integrable_const 1)]
      simp [hZ]
    rw [e, abs_neg, hI, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae
      ((hEi.sub (integrable_const 1)).abs) (hAi.abs.const_mul _) ?_)
    filter_upwards [hAb] with x hx
    refine (Real.abs_exp_sub_one_le_abs_mul_exp_abs (A x)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx) (abs_nonneg _)
  have hρ : |∫ x, (f x - mf) * R x ∂μ| ≤ B * Real.exp a * ∫ x, A x ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae hfmfR.abs
      (hA2.const_mul _) ?_)
    filter_upwards [hfmf, hRle] with x h1 h2
    rw [abs_mul, abs_of_nonneg (hR0 x)]
    calc |f x - mf| * R x ≤ (2 * B) * (Real.exp a / 2 * A x ^ 2) :=
          mul_le_mul h1 h2 (hR0 x) (by positivity)
      _ = B * Real.exp a * A x ^ 2 := by ring
  -- assembly
  have hexpr : ∫ x, f x ∂(μ.tilted A) - mf - cov =
      cov * (1 - Z) * Z⁻¹ + (∫ x, (f x - mf) * R x ∂μ) * Z⁻¹ := by
    rw [integral_tilted_eq_div, hkey, ← hZ]
    generalize ∫ x, (f x - mf) * R x ∂μ = ρ
    field_simp
    ring
  rw [hexpr]
  have hea : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [← Real.exp_add]; ring_nf
  have hZinv0 : 0 ≤ Z⁻¹ := inv_nonneg.2 hZpos.le
  calc |cov * (1 - Z) * Z⁻¹ + (∫ x, (f x - mf) * R x ∂μ) * Z⁻¹|
      ≤ |cov| * |1 - Z| * Z⁻¹ + |∫ x, (f x - mf) * R x ∂μ| * Z⁻¹ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hZinv0]
    _ ≤ (2 * B * I) * (Real.exp a * I) * Real.exp a +
          (B * Real.exp a * ∫ x, A x ^ 2 ∂μ) * Real.exp a := by
        gcongr
    _ = 2 * B * Real.exp (2 * a) * I ^ 2 + B * Real.exp (2 * a) * ∫ x, A x ^ 2 ∂μ := by
        rw [hea]; ring
    _ ≤ 2 * B * Real.exp (2 * a) * (∫ x, A x ^ 2 ∂μ) +
          B * Real.exp (2 * a) * ∫ x, A x ^ 2 ∂μ := by gcongr
    _ = 3 * Real.exp (2 * a) * B * ∫ x, A x ^ 2 ∂μ := by ring

end MeasureTheory
