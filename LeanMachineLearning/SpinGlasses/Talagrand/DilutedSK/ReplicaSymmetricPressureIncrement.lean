/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PressureDerivativeComparison
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricPressureLimit
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCost
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricPressure
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ApproximateDerivativeLimit
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ClauseMagnetizationComparison

/-!
# Lemma 6.4.10: the increment of the free energy in the rate

The pressure term `h(t) = (1/p) ∫ ∫ log ⟨exp θ_x⟩_y dμ_t^{⊗p}(y) dν(x)` is Lipschitz in the rate `t`
(Lemma 6.3.4 and the Lipschitz estimate for `log ⟨g⟩_y`), and `p_M'` is within `K / M` of `h`
(Lemma 6.4.12), so the mean value inequality gives
`|M p_M(γ) - M p_M(γ_-) - γ q h(γ)| ≤ γ q (K + L γ q) / M` for `γ_- = γ (M - q) / M`.
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {q : ℕ}

/-- **The pressure term is Lipschitz in the law of the magnetizations:** for two laws `μ₁`, `μ₂`
concentrated on `[-1, 1]` at transport cost `c` for the distance,
`|∫ ∫ log ⟨exp θ_x⟩_y dμ₁^{⊗p} dν - ∫ ∫ log ⟨exp θ_x⟩_y dμ₂^{⊗p} dν| ≤ 2 p c ∫ e^{2 S_θ} dν`. -/
theorem abs_integral_integral_log_average_sub_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} (hθm' : ∀ s, Measurable fun x => θ x s)
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hSint : Integrable Sθ ν)
    (hE : Integrable (fun t => exp (2 * Sθ t)) ν) {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : μ₁ (Set.Icc (-1 : ℝ) 1) = 1)
    (h₂ : μ₂ (Set.Icc (-1 : ℝ) 1) = 1) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : transportCost (fun z => edist z.1 z.2) μ₁ μ₂ ≤ ENNReal.ofReal c) :
    |∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
          (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
            ∂Measure.pi (fun _ : Fin (q + 1) => μ₁) ∂ν -
      ∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
          (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
            ∂Measure.pi (fun _ : Fin (q + 1) => μ₂) ∂ν| ≤
      2 * (q + 1) * c * ∫ x, exp (2 * Sθ x) ∂ν := by
  have hbox : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Icc (-1 : ℝ) 1) = 1 →
      ∀ᵐ y ∂(Measure.pi fun _ : Fin (q + 1) => μ), ∀ ℓ, |y ℓ| ≤ 1 := fun μ _ hμ => by
    rw [ae_all_iff]
    intro i
    have : ∀ᵐ x ∂μ, |x| ≤ 1 :=
      (ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)).mono fun x hx => abs_le.2 hx
    exact (measurePreserving_eval (fun _ : Fin (q + 1) => μ) i).quasiMeasurePreserving.ae
      (p := fun x : ℝ => |x| ≤ 1) this
  have hcost : transportCost (fun z : (Fin (q + 1) → ℝ) × (Fin (q + 1) → ℝ) =>
      ∑ i ∈ Finset.univ.map (Function.Embedding.refl (Fin (q + 1))), edist (z.1 i) (z.2 i))
      (Measure.pi fun _ : Fin (q + 1) => μ₁) (Measure.pi fun _ : Fin (q + 1) => μ₂) ≤
      ENNReal.ofReal ((q + 1) * c) := by
    have := transportCost_pi_le (fun _ : Fin (q + 1) => fun z : ℝ × ℝ => edist z.1 z.2)
      (fun _ => measurable_edist) (fun _ => μ₁) (fun _ => μ₂)
    simp only [Finset.map_refl] at *
    refine this.trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ((q + 1 : ℕ) : ℝ≥0∞) * transportCost (fun z => edist z.1 z.2) μ₁ μ₂
        ≤ ((q + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal c := mul_le_mul' le_rfl hc
      _ = ENNReal.ofReal ((q + 1) * c) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show ((q : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
  have hpt : ∀ x, |(∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
          (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
            ∂Measure.pi (fun _ : Fin (q + 1) => μ₁)) -
      ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
          (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
            ∂Measure.pi (fun _ : Fin (q + 1) => μ₂)| ≤ 2 * ((q + 1) * c) * exp (2 * Sθ x) := by
    intro x
    have hg0 : ∀ s : Fin (q + 1) → ℤˣ, exp (-Sθ x) ≤ exp (θ x s) := fun s =>
      Real.exp_le_exp.2 (by linarith [(abs_le.1 (hθ x s)).1])
    have hgS : ∀ s : Fin (q + 1) → ℤˣ, exp (θ x s) ≤ exp (Sθ x) := fun s =>
      Real.exp_le_exp.2 (by linarith [(abs_le.1 (hθ x s)).2])
    have := abs_integral_log_hypercube_sub_le_of_transportCost
      (Function.Embedding.refl (Fin (q + 1))) hg0 hgS
      (L := Measure.pi fun _ : Fin (q + 1) => μ₁) (ρ := Measure.pi fun _ : Fin (q + 1) => μ₂)
      (hbox μ₁ h₁) (hbox μ₂ h₂) hcost (by positivity)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hI₁ := integrable_integral_log_average_hypercube hθm' hθ hSint h₁
  have hI₂ := integrable_integral_log_average_hypercube hθm' hθ hSint h₂
  rw [← integral_sub hI₁ hI₂]
  refine (abs_integral_le_integral_abs).trans ?_
  calc _ ≤ ∫ x, 2 * ((q + 1) * c) * exp (2 * Sθ x) ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hE.const_mul _)
          (ae_of_all _ hpt)
    _ = _ := by rw [integral_const_mul]; ring

/-- **(6.10) implies (6.52).** `16 γ₀ p E S e^{4S} ≤ 1` gives `4 t p E S e^{2S} ≤ 1` for every
`0 ≤ t ≤ γ₀`. -/
theorem four_mul_integral_mul_exp_two_le_one {Sθ : T → ℝ} {ν : Measure T}
    (hS0 : ∀ x, 0 ≤ Sθ x) (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) {γ₀ t : ℝ}
    (ht : t ≤ γ₀) (ht0 : 0 ≤ t)
    (h610 : 16 * γ₀ * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1) :
    4 * t * ((q : ℝ) + 1) * ∫ x, Sθ x * exp (2 * Sθ x) ∂ν ≤ 1 := by
  have hq : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
  refine mul_integral_mul_exp_mul_le_of_le (c' := 16 * γ₀ * ((q : ℝ) + 1)) (ae_of_all _ hS0)
    (by norm_num) hU (mul_nonneg (mul_nonneg (by norm_num) ht0) hq) ?_ (by simpa using h610)
  nlinarith [mul_le_mul_of_nonneg_right ht hq, mul_nonneg (ht0.trans ht) hq]

/-- The pressure term is Lipschitz in the rate: if `μ₁` and `μ₂` are fixed points of `T_t` and `T_γ`
with `t, γ ≤ γ₀`, their pressure terms differ by at most `8 E e^{2 S_θ} |t - γ|`. -/
private theorem abs_pressureTerm_fixedPoints_sub_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) {γ₀ : ℝ}
    (h610 : 16 * γ₀ * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    {t γ : ℝ≥0} (ht : (t : ℝ) ≤ γ₀) (hγ : (γ : ℝ) ≤ γ₀) {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : μ₁ (Set.Icc (-1 : ℝ) 1) = 1)
    (h₂ : μ₂ (Set.Icc (-1 : ℝ) 1) = 1) (hfix₁ : dilutedFieldOperator θ ν t μ₁ = μ₁)
    (hfix₂ : dilutedFieldOperator θ ν γ μ₂ = μ₂) :
    |((q + 1 : ℕ) : ℝ)⁻¹ * ∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
          (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
            ∂Measure.pi (fun _ : Fin (q + 1) => μ₁) ∂ν -
        ((q + 1 : ℕ) : ℝ)⁻¹ * ∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
          (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
            ∂Measure.pi (fun _ : Fin (q + 1) => μ₂) ∂ν| ≤
      8 * (∫ x, exp (2 * Sθ x) ∂ν) * |(t : ℝ) - γ| := by
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hU2 : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν :=
    integrable_mul_exp_mul_of_le hSm.aemeasurable (ae_of_all _ hS0) (by norm_num) hU
  have hc := transportCost_fixedPoints_le_abs hθm hθ hSm ν t γ hU2
    (four_mul_integral_mul_exp_two_le_one hS0 hU ht t.val_nonneg h610)
    (four_mul_integral_mul_exp_two_le_one hS0 hU hγ γ.val_nonneg h610) h₁ h₂ hfix₁ hfix₂
  have h := abs_integral_integral_log_average_sub_le
    (fun s => hθm.comp measurable_prodMk_right) hθ
    (integrable_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) zero_le_two hU2)
    (integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) 2 hU2) h₁ h₂
    (c := 4 * |(t : ℝ) - γ|) (by positivity)
    (hc.trans_eq (by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]))
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((q + 1 : ℕ) : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

/-- **The derivative of the free energy near the rate `γ`.** At every `t ∈ (0, γ]` the derivative of
`p_N` is within `K_x / N + 8 E e^{2 S_θ} (γ - t)` of the pressure term at the rate `γ`, with `K_x`
the constant of `exists_hasDerivAt_dilutedPressure_sub_le`. -/
theorem exists_hasDerivAt_dilutedPressure_sub_fixedPoint_le {ι : Type} [Fintype ι] [LinearOrder ι]
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) {γ₀ : ℝ}
    (h610 : 16 * γ₀ * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (hqN : q + 1 ≤ Fintype.card ι) {t γ : ℝ≥0} (ht0 : 0 < t) (htγ : t ≤ γ) (hγ : (γ : ℝ) ≤ γ₀)
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ (Set.Icc (-1 : ℝ) 1) = 1) (h₂ : μ₂ (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix₁ : dilutedFieldOperator θ ν t μ₁ = μ₁) (hfix₂ : dilutedFieldOperator θ ν γ μ₂ = μ₂)
    {K₁ : ℝ} (hcost : replicaSymmetricCost θ ν t (Fintype.card ι) (q + 1) ≤ K₁ / Fintype.card ι) :
    ∃ d : ℝ, HasDerivAt (dilutedPressure ι (q + 1) θ ν) d t ∧
      |d - ((q + 1 : ℕ) : ℝ)⁻¹ * ∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
          (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
            ∂Measure.pi (fun _ : Fin (q + 1) => μ₂) ∂ν| ≤
        ((q + 1 : ℕ) : ℝ)⁻¹ * ((2 * (q + 1) * (q + 2) *
          max 1 (4 * (q + 1 : ℕ) * γ₀ * ((q + 1 : ℕ) * (1 + γ₀) + 1)) + 2 * K₁) *
          ∫ x, exp (2 * Sθ x) ∂ν) / Fintype.card ι +
        8 * (∫ x, exp (2 * Sθ x) ∂ν) * ((γ : ℝ) - t) := by
  have ht : (t : ℝ) ≤ γ₀ := le_trans (by exact_mod_cast htγ) hγ
  obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_dilutedPressure_sub_le (ι := ι) hθm hSm hθ hU h610 hqN
    ht0 ht h₁ hfix₁ hcost
  have h := abs_pressureTerm_fixedPoints_sub_le hθm hSm hθ hU h610 ht hγ h₁ h₂ hfix₁ hfix₂
  rw [abs_sub_comm (t : ℝ), abs_of_nonneg (a := (γ : ℝ) - t)
    (sub_nonneg.2 (by exact_mod_cast htγ))] at h
  exact ⟨d, hd, (abs_sub_le _ _ _).trans (add_le_add hdb h)⟩

/-- **Lemma 6.4.10 (6.108).** Under (6.62), Theorem 6.4.1 for `p = q + 1` sites (`hcost`) and fixed
points `μ_t` of `T_t` (`0 < t ≤ γ₀`), for a system of `M ≥ p + 1` sites and `γ_- = γ (M - q) / M`,
`|M p_M(γ) - M p_M(γ_-) - γ q (1/p) ∫ ∫ log ⟨exp θ_x⟩_y dμ_γ^{⊗p}(y) dν(x)| ≤
 γ q (K_x + 8 E e^{2 S_θ} γ q) / M`, with `K_x` the constant of
`exists_hasDerivAt_dilutedPressure_sub_le` (`p_M'` is within `K_x / M` of the pressure term). -/
theorem abs_sub_dilutedPressure_increment_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) {γ₀ : ℝ}
    (h610 : 16 * γ₀ * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1) {K₁ : ℝ}
    (hcost : ∀ (N : ℕ) (γ : ℝ≥0), (γ : ℝ) ≤ γ₀ → q + 2 ≤ N →
      replicaSymmetricCost θ ν γ N (q + 1) ≤ K₁ / N)
    (μ : ℝ≥0 → Measure ℝ) (hμp : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → IsProbabilityMeasure (μ t))
    (hμ : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → μ t (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → dilutedFieldOperator θ ν t (μ t) = μ t)
    (hq : 1 ≤ q) {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ : (γ : ℝ) ≤ γ₀) {M : ℕ} (hM : q + 2 ≤ M) :
    |M * dilutedPressure (Fin M) (q + 1) θ ν γ -
        M * dilutedPressure (Fin M) (q + 1) θ ν ((γ : ℝ) * ((M : ℝ) - q) / M) -
        γ * q * (((q + 1 : ℕ) : ℝ)⁻¹ * ∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
          (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
            ∂Measure.pi (fun _ : Fin (q + 1) => μ γ) ∂ν)| ≤
      γ * q * (((q + 1 : ℕ) : ℝ)⁻¹ * ((2 * (q + 1) * (q + 2) *
          max 1 (4 * (q + 1 : ℕ) * γ₀ * ((q + 1 : ℕ) * (1 + γ₀) + 1)) + 2 * K₁) *
          ∫ x, exp (2 * Sθ x) ∂ν) + 8 * (∫ x, exp (2 * Sθ x) ∂ν) * (γ * q)) / M := by
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hSint : Integrable Sθ ν :=
    integrable_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) (by norm_num) hU
  have hE20 : 0 ≤ ∫ x, exp (2 * Sθ x) ∂ν := integral_nonneg fun x => (exp_pos _).le
  have hMq : (0 : ℝ) < (M : ℝ) - q := by
    have : (q : ℝ) + 2 ≤ M := by exact_mod_cast hM
    linarith
  have hM0 : (0 : ℝ) < M := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  set a : ℝ := (γ : ℝ) * ((M : ℝ) - q) / M with ha
  have ha0 : 0 < a := by positivity
  have hba : (γ : ℝ) - a = γ * q / M := by rw [ha]; field_simp; ring
  have hab : a < γ := by rw [← sub_pos, hba]; positivity
  have hcard : Fintype.card (Fin M) = M := Fintype.card_fin M
  have hqN : q + 1 ≤ Fintype.card (Fin M) := by rw [hcard]; omega
  have hcont : ContinuousOn (dilutedPressure (Fin M) (q + 1) θ ν) (Set.Icc a γ) :=
    (continuousOn_dilutedPressure θ (by omega) hqN ν Sθ hSint hθ
      fun s => hθm.comp measurable_prodMk_right).mono fun t ht => ha0.le.trans ht.1
  have := hμp γ hγ0 hγ
  have key := norm_sub_sub_smul_le_of_norm_deriv_sub_le hab.le hcont fun t ht => by
    lift t to ℝ≥0 using (ha0.trans ht.1).le
    have ht0 : 0 < t := by exact_mod_cast ha0.trans ht.1
    have htγ : (t : ℝ) ≤ γ₀ := ht.2.le.trans hγ
    have := hμp t ht0 htγ
    obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_dilutedPressure_sub_fixedPoint_le (ι := Fin M) hθm hSm
      hθ hU h610 hqN ht0 (by exact_mod_cast ht.2.le) hγ (hμ t ht0 htγ) (hμ γ hγ0 hγ)
      (hfix t ht0 htγ) (hfix γ hγ0 hγ) (by simpa [hcard] using hcost M t htγ hM)
    exact ⟨d, hd, hdb.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1.le _) (by positivity)))⟩
  rw [smul_eq_mul, Real.norm_eq_abs, hba, hcard] at key
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left key hM0.le).trans_eq ?_)
  · rw [← abs_of_pos hM0, ← abs_mul, abs_of_pos hM0]
    congr 1
    field_simp
  · field_simp

end SpinGlasses
