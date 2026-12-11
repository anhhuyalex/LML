/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PressureDerivativeComparison
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricPressureLimit

/-!
# Lemma 6.4.10: the increment of the free energy in the rate

The pressure term `h(t) = (1/p) ∫ ∫ log ⟨exp θ_x⟩_y dμ_t^{⊗p}(y) dν(x)` is Lipschitz in the rate `t`
(Lemma 6.3.4 and the Lipschitz estimate for `log ⟨g⟩_y`), and `p_M'` is within `K / M` of `h`
(Lemma 6.4.12), so the mean value inequality gives
`|M p_M(γ) - M p_M(γ_-) - γ q h(γ)| ≤ γ q (K + L γ q) / M` for `γ_- = γ (M - q) / M`.
-/

@[expose] public section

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
    (hc : transportCost (fun x y => edist x y) μ₁ μ₂ ≤ ENNReal.ofReal c) :
    |∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
          (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
            ∂Measure.pi (fun _ : Fin (q + 1) => μ₁) ∂ν -
      ∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
          (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
            ∂Measure.pi (fun _ : Fin (q + 1) => μ₂) ∂ν| ≤
      2 * (q + 1) * c * ∫ x, exp (2 * Sθ x) ∂ν := by
  classical
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hbox : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Icc (-1 : ℝ) 1) = 1 →
      ∀ᵐ y ∂(Measure.pi fun _ : Fin (q + 1) => μ), ∀ ℓ, |y ℓ| ≤ 1 := fun μ _ hμ => by
    rw [ae_all_iff]
    intro i
    have : ∀ᵐ x ∂μ, |x| ≤ 1 :=
      (ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)).mono fun x hx => abs_le.2 hx
    exact (measurePreserving_eval (fun _ : Fin (q + 1) => μ) i).quasiMeasurePreserving.ae
      (p := fun x : ℝ => |x| ≤ 1) this
  have hcost : transportCost (fun x y : Fin (q + 1) → ℝ =>
      ∑ i ∈ Finset.univ.map (Function.Embedding.refl (Fin (q + 1))), edist (x i) (y i))
      (Measure.pi fun _ : Fin (q + 1) => μ₁) (Measure.pi fun _ : Fin (q + 1) => μ₂) ≤
      ENNReal.ofReal ((q + 1) * c) := by
    have := transportCost_pi_le (fun _ : Fin (q + 1) => fun a b : ℝ => edist a b)
      (fun _ => measurable_edist) (fun _ => μ₁) (fun _ => μ₂)
    simp only [Finset.map_refl] at *
    refine this.trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ((q + 1 : ℕ) : ℝ≥0∞) * transportCost (fun x y => edist x y) μ₁ μ₂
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
  classical
  have hθm' : ∀ s, Measurable fun x => θ x s := fun s => hθm.comp measurable_prodMk_right
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hE4 : Integrable (fun t => exp (4 * Sθ t)) ν :=
    integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) 4 hU
  have hE : Integrable (fun t => exp (2 * Sθ t)) ν :=
    hE4.mono' (Real.measurable_exp.comp (hSm.const_mul 2)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact Real.exp_le_exp.2 (by linarith [hS0 x]))
  have hSint : Integrable Sθ ν := by
    refine hE.mono' hSm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hS0 x)]
    have h1 := Real.add_one_le_exp (2 * Sθ x)
    linarith [hS0 x]
  have hU2 : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν :=
    hU.mono' (hSm.mul (Real.measurable_exp.comp (hSm.const_mul 2))).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hS0 x) (exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hS0 x])) (hS0 x))
  have hI2 : ∫ t, Sθ t * exp (2 * Sθ t) ∂ν ≤ ∫ t, Sθ t * exp (4 * Sθ t) ∂ν :=
    integral_mono hU2 hU fun x => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith [hS0 x])) (hS0 x)
  have hI0 : 0 ≤ ∫ t, Sθ t * exp (2 * Sθ t) ∂ν :=
    integral_nonneg fun x => mul_nonneg (hS0 x) (exp_pos _).le
  have hγ₀ : 0 ≤ γ₀ := (γ.2).trans hγ
  have h632 : ∀ t : ℝ≥0, (t : ℝ) ≤ γ₀ → 4 * (t : ℝ) * ((q : ℝ) + 1) *
      ∫ x, Sθ x * exp (2 * Sθ x) ∂ν ≤ 1 := fun t ht => by
    have h1 : 16 * γ₀ * ((q : ℝ) + 1) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 := by
      simpa using h610
    have hq : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hI2
        (by positivity : (0 : ℝ) ≤ 4 * (t : ℝ) * ((q : ℝ) + 1)),
      mul_nonneg hγ₀ hq, mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤
        4 * ((q : ℝ) + 1) * ∫ x, Sθ x * exp (2 * Sθ x) ∂ν)]
  set E2 : ℝ := ∫ x, exp (2 * Sθ x) ∂ν with hE2
  have hE20 : 0 ≤ E2 := integral_nonneg fun x => (exp_pos _).le
  set Kx : ℝ := ((q + 1 : ℕ) : ℝ)⁻¹ * ((2 * (q + 1) * (q + 2) *
    max 1 (4 * (q + 1 : ℕ) * γ₀ * ((q + 1 : ℕ) * (1 + γ₀) + 1)) + 2 * K₁) * E2) with hKx
  have hMq : (0 : ℝ) < (M : ℝ) - q := by
    have : (q : ℝ) + 2 ≤ M := by exact_mod_cast hM
    linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hγpos : (0 : ℝ) < γ := by exact_mod_cast hγ0
  set a : ℝ := (γ : ℝ) * ((M : ℝ) - q) / M with ha
  have ha0 : 0 < a := by positivity
  have hba : (γ : ℝ) - a = γ * q / M := by rw [ha]; field_simp; ring
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hab : a < γ := by rw [← sub_pos, hba]; positivity
  set f : ℝ → ℝ := dilutedPressure (Fin M) (q + 1) θ ν with hf
  have hcard : Fintype.card (Fin M) = M := Fintype.card_fin M
  have hqN : q + 1 ≤ Fintype.card (Fin M) := by rw [hcard]; omega
  set H : ℝ≥0 → ℝ := fun t => ((q + 1 : ℕ) : ℝ)⁻¹ * ∫ x, ∫ y : Fin (q + 1) → ℝ,
    log (∑ s : Fin (q + 1) → ℤˣ, (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
      ∂Measure.pi (fun _ : Fin (q + 1) => μ t) ∂ν with hH
  have hcont : ContinuousOn f (Set.Icc a γ) :=
    (continuousOn_dilutedPressure θ (by omega) hqN ν Sθ hSint hθ hθm').mono
      (fun t ht => Set.mem_Ici.2 (ha0.le.trans ht.1))
  have hHlip : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → |H t - H γ| ≤ 8 * E2 * |(t : ℝ) - γ| := by
    intro t ht htγ
    have h1 := hμp t ht htγ
    have h2 := hμp γ hγ0 hγ
    have hc := transportCost_fixedPoints_le_abs hθm hθ hSm ν t γ hU2 (h632 t htγ) (h632 γ hγ)
      (hμ t ht htγ) (hμ γ hγ0 hγ) (hfix t ht htγ) (hfix γ hγ0 hγ)
    have hc' : transportCost (fun x y => edist x y) (μ t) (μ γ) ≤
        ENNReal.ofReal (4 * |(t : ℝ) - γ|) := by
      refine hc.trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by norm_num)]
      simp
    have := abs_integral_integral_log_average_sub_le hθm' hθ hSint hE (hμ t ht htγ)
      (hμ γ hγ0 hγ) (by positivity) hc'
    simp only [hH, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) <
      ((q + 1 : ℕ) : ℝ)⁻¹)]
    calc _ ≤ ((q + 1 : ℕ) : ℝ)⁻¹ * (2 * (q + 1) * (4 * |(t : ℝ) - γ|) * E2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 8 * E2 * |(t : ℝ) - γ| := by
          field_simp
          push_cast
          ring
  have hd : ∀ t ∈ Set.Ioo a (γ : ℝ), ∃ d, HasDerivAt f d t ∧
      ‖d - H γ‖ ≤ Kx / M + 8 * E2 * ((γ : ℝ) - a) := by
    intro t ht
    have htpos : (0 : ℝ≥0) < t.toNNReal := by simpa using ha0.trans ht.1
    have ht' : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t (ha0.trans ht.1).le
    have htγ : (t.toNNReal : ℝ) ≤ γ₀ := by rw [ht']; exact ht.2.le.trans hγ
    have := hμp _ htpos htγ
    obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_dilutedPressure_sub_le (ι := Fin M)
      hθm hSm hθ hU h610 hqN htpos htγ (hμ _ htpos htγ) (hfix _ htpos htγ)
      (K₁ := K₁) (by simpa [hcard] using hcost M t.toNNReal htγ hM)
    rw [ht'] at hd
    refine ⟨d, hd, ?_⟩
    have hc : ((Fintype.card (Fin M) : ℕ) : ℝ) = M := by rw [hcard]
    rw [hc] at hdb
    have h1 : |d - H t.toNNReal| ≤ Kx / M := hdb.trans (le_of_eq (by simp only [hKx]; ring))
    have h2 := hHlip t.toNNReal htpos htγ
    rw [ht'] at h2
    rw [Real.norm_eq_abs]
    calc |d - H γ| = |(d - H t.toNNReal) + (H t.toNNReal - H γ)| := by ring_nf
      _ ≤ |d - H t.toNNReal| + |H t.toNNReal - H γ| := abs_add_le _ _
      _ ≤ Kx / M + 8 * E2 * |t - γ| := add_le_add h1 h2
      _ ≤ Kx / M + 8 * E2 * ((γ : ℝ) - a) := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.2 ht.2)]
          have : (γ : ℝ) - t ≤ (γ : ℝ) - a := by linarith [ht.1]
          nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hE20]
  have key := norm_sub_sub_smul_le_of_norm_deriv_sub_le hab.le hcont hd
  rw [smul_eq_mul] at key
  have hMγ : (M : ℝ) * ((γ : ℝ) - a) = γ * q := by rw [hba]; field_simp
  have e1 : (M : ℝ) * f γ - M * f a - γ * q * H γ = M * (f γ - f a - ((γ : ℝ) - a) * H γ) := by
    rw [mul_sub, mul_sub, mul_assoc, ← mul_assoc ((M : ℝ)) ((γ : ℝ) - a), hMγ]
    ring
  have hMpos : (0 : ℝ) < M := hM0
  change |(M : ℝ) * f γ - M * f a - γ * q * H γ| ≤ _
  rw [e1, abs_mul, abs_of_pos hMpos]
  calc (M : ℝ) * |f γ - f a - ((γ : ℝ) - a) * H γ|
      ≤ M * (((γ : ℝ) - a) * (Kx / M + 8 * E2 * ((γ : ℝ) - a))) :=
        mul_le_mul_of_nonneg_left key hMpos.le
    _ = (M * ((γ : ℝ) - a)) * (Kx / M + 8 * E2 * ((γ : ℝ) - a)) := by ring
    _ = γ * q * (Kx + 8 * E2 * (γ * q)) / M := by
        rw [hMγ, hba]
        field_simp

end SpinGlasses
