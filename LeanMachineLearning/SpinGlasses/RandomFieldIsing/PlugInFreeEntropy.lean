/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.IntervalIntegralBound
public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.MagnetizationConcentration
public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.PlugInMagnetization

/-!
# The free entropy increment is a function of the mean magnetization, for almost all fields

Krzakala--Zdeborová, Exercise 2.2 (3).  Let `A_N(B)` be the increment `E log Z_{N+1} - E log Z_N`
of the random field Ising model with i.i.d. fields `h_i + B`, and let
`M_N(B) = E [-β ⟨S̄⟩² / 2 + log (2 cosh (β (⟨S̄⟩ + h' )))]` be the expression in which the Gibbs
average inside the logarithm of the cavity formula has been replaced by its value at the mean
magnetization.  The cavity formula (`abs_integral_log_rfimPartition_succ_sub_le`), the plug-in
bound (`abs_log_rfim_cavity_sub_le`) and the field-integrated variance bound
(`integral_gibbs_variance_magnetization_le`) give, for every `η > 0`,
`∫_{B₁}^{B₂} |A_N(B) - M_N(B)| dB`
`  ≤ (B₂ - B₁) 2 β / (N + 1) + 2 β e^{4 β} (η (B₂ - B₁) / 2 + 1 / (β N η))`,
so `A_N(B) - M_N(B) → 0` in `L¹([B₁, B₂])`, hence in measure and almost everywhere in `B` along a
subsequence.

* `abs_freeEntropyIncrement_sub_plugIn_le`: the bound for a fixed law of the fields.
* `integral_abs_freeEntropyIncrement_sub_plugIn_le`: the bound integrated over the external
  field.
* `tendsto_integral_abs_freeEntropyIncrement_sub_plugIn`: the limit `N → ∞`.
-/

@[expose] public section

open MeasureTheory Function Filter Topology

namespace SpinGlasses

variable {N : ℕ} {β : ℝ}

/-- The pointwise plug-in bound, with the square root of the variance `V` traded for
`η / 2 + V / (2 η)`. -/
theorem abs_log_rfim_cavity_sub_plugIn_le (hβ : 0 ≤ β) {η : ℝ} (hη : 0 < η)
    (h : Fin N → ℝ) (h' : ℝ) :
    |Real.log (∑ ρ, rfimGibbsWeight β h ρ *
      (Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2) *
        (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + h'))))) -
        (-(β / 2) * rfimMagnetization β h ^ 2 +
      Real.log (2 * Real.cosh (β * (rfimMagnetization β h + h'))))| ≤
      2 * β * Real.exp (4 * β) * (η / 2 +
        (∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 -
        rfimMagnetization β h ^ 2) / (2 * η)) := by
  refine (abs_log_rfim_cavity_sub_le hβ h h').trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hV := rfimMagnetization_variance_nonneg (β := β) h
  revert hV
  generalize (∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 -
        rfimMagnetization β h ^ 2) = V
  intro hV
  have key : η / 2 + V / (2 * η) = (η ^ 2 + V) / (2 * η) := by field_simp
  rw [key, le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt hV, sq_nonneg (Real.sqrt V - η)]

@[fun_prop]
private theorem measurable_rfim_variance (β : ℝ) :
    Measurable fun h : Fin N → ℝ => (∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 -
        rfimMagnetization β h ^ 2) := by
  fun_prop

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The free entropy increment is the plug-in value, up to the Gibbs variance**
(Exercise 2.2 (3), for a fixed law of the fields). For `β ≥ 0`, `N ≠ 0` and `η > 0`,
`|E log Z_{N+1} - E log Z_N - E [-β ⟨S̄⟩² / 2 + log (2 cosh (β (⟨S̄⟩ + h')))]|` is at most
`2 β / (N + 1) + 2 β e^{4 β} (η / 2 + E Var(S̄) / (2 η))`. -/
theorem abs_freeEntropyIncrement_sub_plugIn_le (hμ : Integrable id μ) (hβ : 0 ≤ β)
    (hN : N ≠ 0) {η : ℝ} (hη : 0 < η) :
    |(∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin (N + 1) => μ) -
        ∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin N => μ)) -
        ∫ p, (-(β / 2) * rfimMagnetization β p.1 ^ 2 +
      Real.log (2 * Real.cosh (β * (rfimMagnetization β p.1 + p.2))))
        ∂((Measure.pi fun _ : Fin N => μ).prod (μ))| ≤
      2 * (β / ((N : ℝ) + 1)) + 2 * β * Real.exp (4 * β) *
        (η / 2 + (∫ h, (∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 -
        rfimMagnetization β h ^ 2)
          ∂(Measure.pi fun _ : Fin N => μ)) / (2 * η)) := by
  set ν : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => μ with hν
  set P : Measure ((Fin N → ℝ) × ℝ) := ν.prod μ with hP
  set C : ℝ := 2 * β * Real.exp (4 * β) with hC
  have hC0 : 0 ≤ C := by positivity
  set c : (Fin N → ℝ) × ℝ → ℝ := fun p => Real.log (∑ ρ, rfimGibbsWeight β p.1 ρ *
      (Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2) *
        (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + p.2))))) with hc
  set G : (Fin N → ℝ) × ℝ → ℝ := fun p => (-(β / 2) * rfimMagnetization β p.1 ^ 2 +
      Real.log (2 * Real.cosh (β * (rfimMagnetization β p.1 + p.2)))) with hG
  set V : (Fin N → ℝ) → ℝ := fun h => (∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N)
      ^ 2 -
        rfimMagnetization β h ^ 2) with hVdef
  set f : (Fin N → ℝ) → ℝ := fun h => C * (η / 2 + V h / (2 * η)) with hf
  have hVm : Measurable V := measurable_rfim_variance β
  have hfm : Measurable f :=
    measurable_const.mul (measurable_const.add (hVm.div_const _))
  have hV0 : ∀ h, 0 ≤ V h := fun h => rfimMagnetization_variance_nonneg h
  have hV1 : ∀ h, V h ≤ 1 := fun h => rfimMagnetization_variance_le_one h
  have hcm : Measurable c := by
    refine Measurable.log ?_
    fun_prop
  have hGm : Measurable G := by
    have hmag : Measurable fun p : (Fin N → ℝ) × ℝ => rfimMagnetization β p.1 := by fun_prop
    exact (measurable_const.mul (hmag.pow_const 2)).add
      ((Real.continuous_log_two_mul_cosh.comp (continuous_const.mul continuous_id)).measurable.comp
        (hmag.add measurable_snd))
  have hf_bd : ∀ h, ‖f h‖ ≤ C * (η / 2 + 1 / (2 * η)) := fun h => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      have := hV0 h
      positivity)]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hC0
    exact div_le_div_of_nonneg_right (hV1 h) (by positivity)
  have hf_int : Integrable f ν :=
    Integrable.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ hf_bd)
  have hB_int : Integrable (fun p : (Fin N → ℝ) × ℝ => f p.1) P :=
    (measurePreserving_fst (μ := ν) (ν := μ)).integrable_comp_of_integrable hf_int
  have hcG : ∀ p, ‖c p - G p‖ ≤ f p.1 := fun p => by
    rw [Real.norm_eq_abs]
    exact abs_log_rfim_cavity_sub_plugIn_le hβ hη p.1 p.2
  have hc_int : Integrable c P := integrable_log_rfim_cavity hμ hβ hN
  have hcG_int : Integrable (fun p => c p - G p) P :=
    hB_int.mono' (hcm.sub hGm).aestronglyMeasurable (ae_of_all _ hcG)
  have hG_int : Integrable G P :=
    (hc_int.sub hcG_int).congr (ae_of_all _ fun p => by simp)
  have hcav := abs_integral_log_rfimPartition_succ_sub_le hμ hβ hN
  have hnorm : |∫ p, (c p - G p) ∂P| ≤ ∫ h, f h ∂ν := by
    have := norm_integral_le_of_norm_le hB_int (ae_of_all _ hcG)
    rw [Real.norm_eq_abs, hP, integral_fun_fst f] at this
    simpa using this
  have hVint : Integrable V ν :=
    Integrable.of_bound hVm.aestronglyMeasurable 1 (ae_of_all _ fun h => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hV0 h)]
      exact hV1 h)
  have hfint : ∫ h, f h ∂ν = C * (η / 2 + (∫ h, V h ∂ν) / (2 * η)) := by
    simp only [hf]
    rw [MeasureTheory.integral_const_mul, integral_add (integrable_const _) (hVint.div_const _),
      integral_const, integral_div]
    simp
  rw [integral_sub hc_int hG_int, hfint] at hnorm
  have h1 : |(∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin (N + 1) => μ) -
        ∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin N => μ))
            - ∫ p, c p ∂P| ≤ 2 * (β / ((N : ℝ) + 1)) := hcav
  calc |(∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin (N + 1) => μ) -
        ∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin N => μ)) - ∫ p, G p ∂P|
      = |((∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin (N + 1) => μ) -
        ∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin N => μ)) - ∫ p, c p ∂P) +
          ((∫ p, c p ∂P) - ∫ p, G p ∂P)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 hnorm)

/-- **The free entropy increment is the plug-in value in `L¹` of the external field**
(Krzakala--Zdeborová, Exercise 2.2 (3)). Let `μ` have a finite first moment, `β > 0`, `N ≠ 0`,
`B₁ ≤ B₂` and `η > 0`. For the i.i.d. fields `h i + B` (of law `μ.map (· + B)`),
`∫_{B₁}^{B₂} |A_N(B) - M_N(B)| dB`
`  ≤ (B₂ - B₁) 2 β / (N + 1) + 2 β e^{4 β} (η (B₂ - B₁) / 2 + 1 / (β N η))`,
where `A_N(B) = E log Z_{N+1} - E log Z_N` and `M_N(B) = E [-β ⟨S̄⟩² / 2 + log (2 cosh (β (⟨S̄⟩ +
h')))]`.  Choosing `η = (β N)^{-1/2}` shows that the right side tends to `0` as `N → ∞`. -/
theorem integral_abs_freeEntropyIncrement_sub_plugIn_le (hμ : Integrable id μ)
    (hβ : 0 < β) (hN : N ≠ 0) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) {η : ℝ} (hη : 0 < η) :
    ∫ B in B₁..B₂, |(∫ h, Real.log (rfimPartition β h)
        ∂(Measure.pi fun _ : Fin (N + 1) => μ.map (· + B)) -
        ∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin N => μ.map (· + B))) -
        ∫ p, (-(β / 2) * rfimMagnetization β p.1 ^ 2 +
      Real.log (2 * Real.cosh (β * (rfimMagnetization β p.1 + p.2))))
        ∂((Measure.pi fun _ : Fin N => μ.map (· + B)).prod (μ.map (· + B)))| ≤
      (B₂ - B₁) * (2 * (β / ((N : ℝ) + 1))) +
        2 * β * Real.exp (4 * β) * (η / 2 * (B₂ - B₁) + 1 / (β * N * η)) := by
  set C : ℝ := 2 * β * Real.exp (4 * β) with hC
  set a : ℝ := 2 * (β / ((N : ℝ) + 1)) with ha
  set V : (Fin N → ℝ) → ℝ := fun h => (∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N)
      ^ 2 -
        rfimMagnetization β h ^ 2) with hVdef
  have hVm : Measurable V := measurable_rfim_variance β
  set F : ℝ → (Fin N → ℝ) → ℝ := fun B h => V (fun i => h i + B) with hF
  set W : ℝ → ℝ := fun B => ∫ h, F B h ∂(Measure.pi fun _ : Fin N => μ) with hW
  have hFm : Measurable (uncurry F) := hVm.comp (by fun_prop)
  have hFb : ∀ B h, |F B h| ≤ 1 := fun B h => by
    rw [abs_of_nonneg (rfimMagnetization_variance_nonneg _)]
    exact rfimMagnetization_variance_le_one _
  have hW_int : IntervalIntegrable W volume B₁ B₂ :=
    intervalIntegrable_integral_of_bounded hFm hFb _ _
  have hWle : ∫ B in B₁..B₂, W B ≤ 2 / (β * N) :=
    intervalIntegral_integral_le_of_forall_le hFm hFb hB fun h => by
      refine le_trans (le_of_eq (intervalIntegral.integral_congr fun B _ => ?_))
        (integral_gibbs_variance_magnetization_le hN hβ h B₁ B₂)
      simp only [hF, hVdef, rfimMagnetization_def, sum_rfimGibbsWeight_mul, rfimPartition_def]
  set R : ℝ → ℝ := fun B => (a + C * (η / 2)) + C / (2 * η) * W B with hR
  have hpt : ∀ B, |(∫ h, Real.log (rfimPartition β h)
      ∂(Measure.pi fun _ : Fin (N + 1) => μ.map (· + B)) -
        ∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin N => μ.map (· + B))) -
        ∫ p, (-(β / 2) * rfimMagnetization β p.1 ^ 2 +
      Real.log (2 * Real.cosh (β * (rfimMagnetization β p.1 + p.2))))
        ∂((Measure.pi fun _ : Fin N => μ.map (· + B)).prod (μ.map (· + B)))| ≤ R B := fun B => by
    have : IsProbabilityMeasure (μ.map (· + B)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_id.add_const B).aemeasurable).2 inferInstance
    have hint : Integrable id (μ.map (· + B)) :=
      (integrable_map_measure aestronglyMeasurable_id
        (measurable_id.add_const B).aemeasurable).2
        (show Integrable (fun x => x + B) μ from hμ.add (integrable_const B))
    have h1 := abs_freeEntropyIncrement_sub_plugIn_le (N := N) hint hβ.le hN hη
    -- shifting the law of the fields by `B` shifts the fields
    have hshift : ∫ h, V h ∂(Measure.pi fun _ : Fin N => μ.map (· + B)) = W B := by
      rw [← Measure.pi_map_pi (μ := fun _ : Fin N => μ) (f := fun _ x => x + B)
        (fun _ => (measurable_id.add_const B).aemeasurable)]
      exact integral_map
        (Measurable.of_eval fun i => (measurable_pi_apply i).add_const B).aemeasurable
        hVm.aestronglyMeasurable
    rw [show (∫ h, (∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 -
        rfimMagnetization β h ^ 2)
      ∂(Measure.pi fun _ : Fin N => μ.map (· + B))) = W B from hshift] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [hR, ha, hC]
    field_simp
    ring
  have hR_int : IntervalIntegrable R volume B₁ B₂ :=
    intervalIntegrable_const.add (hW_int.const_mul _)
  calc ∫ B in B₁..B₂, |(∫ h, Real.log (rfimPartition β h)
      ∂(Measure.pi fun _ : Fin (N + 1) => μ.map (· + B)) -
        ∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin N => μ.map (· + B))) -
        ∫ p, (-(β / 2) * rfimMagnetization β p.1 ^ 2 +
      Real.log (2 * Real.cosh (β * (rfimMagnetization β p.1 + p.2))))
        ∂((Measure.pi fun _ : Fin N => μ.map (· + B)).prod (μ.map (· + B)))|
            ≤ ∫ B in B₁..B₂, R B := by
        rw [intervalIntegral.integral_of_le hB, intervalIntegral.integral_of_le hB]
        exact integral_mono_of_nonneg (ae_of_all _ fun B => abs_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB).1 hR_int) (ae_of_all _ hpt)
    _ = (B₂ - B₁) * (a + C * (η / 2)) + C / (2 * η) * ∫ B in B₁..B₂, W B := by
        simp only [hR]
        rw [intervalIntegral.integral_add intervalIntegrable_const (hW_int.const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    _ ≤ (B₂ - B₁) * (a + C * (η / 2)) + C / (2 * η) * (2 / (β * N)) := by
        gcongr
    _ = (B₂ - B₁) * a + C * (η / 2 * (B₂ - B₁) + 1 / (β * N * η)) := by
        field_simp
        ring

/-- **Convergence in `L¹` of the external field** (Krzakala--Zdeborová, Exercise 2.2 (3)): for
`β > 0` and `B₁ ≤ B₂`, `∫_{B₁}^{B₂} |A_N(B) - M_N(B)| dB → 0` as `N → ∞`. In particular
`A_N(B) - M_N(B) → 0` in measure on `[B₁, B₂]`, and almost everywhere along a subsequence. -/
theorem tendsto_integral_abs_freeEntropyIncrement_sub_plugIn (hμ : Integrable id μ)
    (hβ : 0 < β) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    Tendsto (fun N : ℕ => ∫ B in B₁..B₂, |(∫ h, Real.log (rfimPartition β h)
        ∂(Measure.pi fun _ : Fin (N + 1) => μ.map (· + B)) -
        ∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin N => μ.map (· + B))) -
        ∫ p, (-(β / 2) * rfimMagnetization β p.1 ^ 2 +
      Real.log (2 * Real.cosh (β * (rfimMagnetization β p.1 + p.2))))
        ∂((Measure.pi fun _ : Fin N => μ.map (· + B)).prod (μ.map (· + B)))|) atTop (𝓝 0) := by
  set C : ℝ := 2 * β * Real.exp (4 * β) with hC
  set η : ℕ → ℝ := fun N => (Real.sqrt (β * N))⁻¹ with hη
  have h1 : Tendsto (fun N : ℕ => β / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul β
    rw [mul_zero] at this
    exact this.congr fun N => mul_one_div β _
  have h2 : Tendsto η atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hβ))
  have hu : Tendsto (fun N : ℕ => (B₂ - B₁) * (2 * (β / ((N : ℝ) + 1))) +
      C * (η N / 2 * (B₂ - B₁) + η N)) atTop (𝓝 0) := by
    simpa using ((h1.const_mul 2).const_mul (B₂ - B₁)).add
      ((((h2.div_const 2).mul_const (B₂ - B₁)).add h2).const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun N => intervalIntegral.integral_nonneg hB fun _ _ => abs_nonneg _) ?_
  filter_upwards [eventually_ne_atTop 0, eventually_gt_atTop 0] with N hN hN0
  have hpos : 0 < β * N := mul_pos hβ (Nat.cast_pos.2 hN0)
  have hsq := Real.sq_sqrt hpos.le
  have hs : 0 < Real.sqrt (β * N) := Real.sqrt_pos.2 hpos
  refine (integral_abs_freeEntropyIncrement_sub_plugIn_le hμ hβ hN hB (η := η N)
    (inv_pos.2 hs)).trans (le_of_eq ?_)
  have : 1 / (β * N * η N) = η N := by
    simp only [hη]
    generalize Real.sqrt (β * N) = s at hsq hs ⊢
    rw [← hsq]
    field_simp
  rw [this]

end SpinGlasses
