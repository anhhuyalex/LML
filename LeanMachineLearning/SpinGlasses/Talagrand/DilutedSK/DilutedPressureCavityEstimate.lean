/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Nat.ChooseDifference
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityPressureTerm
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityLogAverageIntegral
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.DilutedPressureOrderIso
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PressureCavityIdentity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricPressureIncrement

/-!
# The increment of the free energy under the removal of one site (Talagrand's Lemma 6.4.9)

`dilutedPressureFormula` is the pressure `p(γ)` of (6.105) written for the per-clause model:
`log 2 + E log ⟨Av ℰ_r⟩_X - (γ q / p) E log ⟨exp θ⟩_X`, with `r ~ Po(γ)` terms
`(Θ_j, X_j) ~ (ν.map θ) ⊗ μ^{⊗ q}` in the first expectation and `p = q + 1` means
`y_ℓ ~ μ` in the second, `μ` the fixed point of `T_γ`.

The increment of Lemma 6.4.9 combines the exact cavity identity (6.114), the integrated
comparison `abs_integral_cavity_sub_le` of the Gibbs average with the average over means
`y ~ μ`, the fixed-count computation of the cavity term in `CavityPressureTerm` and Lemma 6.4.10
(the change `γ → γ_-`), for `N = M + 1` sites.

## Main declarations

* `SpinGlasses.dilutedPressureFormula`: the pressure (6.105).
* `SpinGlasses.exists_abs_sub_dilutedPressureFormula_le`: (6.107),
  `|N p_N(γ) - (N - 1) p_{N-1}(γ) - p(γ)| ≤ C / √N`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.9, (6.105),
  (6.107).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {q : ℕ}

/-- **The pressure `p(γ)` of (6.105).** For the law `μ` of the effective field (a fixed point of
`T_γ`),
`p(γ) = log 2 + E log ⟨Av_ε exp ∑_{j ≤ r} Θ_j(σ, ε)⟩_X - (γ q / (q + 1)) E log ⟨exp θ⟩_X`
with `r ~ Po(γ)` terms, `(Θ_j, X_j) ~ (ν.map θ) ⊗ μ^{⊗ q}` and `X` the product measure of the
means. -/
noncomputable def dilutedPressureFormula (θ : T → (Fin (q + 1) → ℤˣ) → ℝ) (ν : Measure T)
    (γ : ℝ≥0) (μ : Measure ℝ) : ℝ :=
  log 2 + (∫ m : ℕ, ∫ z : Fin m → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ),
      log (termsCavityAverage (F := Fin m) (fun j => (z j).1) fun i => (z i.1).2 i.2)
        ∂Measure.pi (fun _ : Fin m => (ν.map θ).prod (Measure.pi fun _ : Fin q => μ))
        ∂poissonMeasure γ) -
    γ * q * (((q + 1 : ℕ) : ℝ)⁻¹ * ∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
      (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
        ∂Measure.pi (fun _ : Fin (q + 1) => μ) ∂ν)

/-- At rate zero the cavity count vanishes and the pressure formula reduces to `log 2`. -/
theorem dilutedPressureFormula_zero (θ : T → (Fin (q + 1) → ℤˣ) → ℝ) (ν : Measure T)
    (μ : Measure ℝ) : dilutedPressureFormula θ ν 0 μ = log 2 := by
  have h (z : Fin 0 → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)) :
      termsCavityAverage (fun j => (z j).1) (fun i => (z i.1).2 i.2) = 1 := by
    norm_num [termsCavityAverage, sum_units_int]
  simp [dilutedPressureFormula, poissonMeasure_zero, h]

/-- **The cavity identity (6.114) with the Gibbs average replaced by the average over means.**
For `N = M + 1` sites, the removed site `a = N`, rates `lam C(M, q) = γ`,
`lam C(M - 1, q) = γ_-` with `γ_- = γ (M - q) / M`, the increment
`N p_N(γ) - M p_M(γ_-)` is within `K / M` of `log 2 + E ∫ log ⟨F⟩_y dμ^{⊗}(y)`, `μ` a fixed
point of `T_γ` and `μ_-` one of `T_{γ_-}`, `F` the cavity observable of the clauses meeting `a`. -/
theorem abs_dilutedPressure_cavity_sub_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hq : 1 ≤ q)
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν)
    {γ γm : ℝ≥0} {γ₀ K₀ K₁ : ℝ}
    (h632 : 4 * γ * (q + 1) * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν ≤ 1)
    (h632m : 4 * γm * (q + 1) * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν ≤ 1) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hγm₀ : (γm : ℝ) ≤ γ₀) {M : ℕ} (hM : q + 2 ≤ M)
    (hC : DilutedPropertyC.{0, 0} (q + 1) θ ν (uniformOn (Set.univ : Set ℤˣ)) M γ₀ K₀ K₀)
    (hγm : (γm : ℝ) = γ * ((M : ℝ) - q) / M) {lam : ℝ≥0}
    (hlamγ : (lam : ℝ) * (M.choose q : ℕ) = γ) (hlamm : (lam : ℝ) * ((M - 1).choose q : ℕ) = γm)
    (hcost : ∀ k : ℕ, replicaSymmetricCost θ ν γm M k ≤ K₁ * (k : ℝ) ^ 3 / M)
    {μm μ : Measure ℝ} [IsProbabilityMeasure μm] [IsProbabilityMeasure μ]
    (hμm : μm (Set.Icc (-1 : ℝ) 1) = 1) (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1)
    (hfixm : dilutedFieldOperator θ ν γm μm = μm) (hfix : dilutedFieldOperator θ ν γ μ = μ) :
    |((M + 1 : ℕ) : ℝ) * dilutedPressure (Fin (M + 1)) (q + 1) θ ν γ -
        M * dilutedPressure (Fin M) (q + 1) θ ν γm - log 2 -
        ∫ ω, cavityLogMean (q + 1) θ (Fin.last M) μ ω
          ∂dilutedDisorder (Fin (M + 1)) (q + 1) ν lam| ≤
      6 * (q : ℝ) ^ 3 * (4 * K₀ + 2 * K₁ + 8 * γ) *
        exp (γ * (exp 1 * ∫ y, exp (2 * Sθ y) ∂ν - 1)) / M := by
  have hθm' : ∀ s, Measurable fun x => θ x s := fun s => hθm.comp measurable_prodMk_right
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hU2 : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν :=
    integrable_mul_exp_mul_of_le hSm.aemeasurable (ae_of_all _ hS0) (by norm_num) hU
  have hE : Integrable (fun t => exp (2 * Sθ t)) ν :=
    integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) 2 hU2
  have hSint : Integrable Sθ ν :=
    integrable_of_integrable_exp_mul hSm.aemeasurable (ae_of_all _ hS0) two_pos hE
  have hMr : (q : ℝ) + 2 ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  set a : Fin (M + 1) := Fin.last M with ha
  have hcard : Fintype.card {j : Fin (M + 1) // j ∉ ({a} : Finset (Fin (M + 1)))} = M := by
    simp [Fintype.card_subtype_compl]
  have hcardι : Fintype.card (Fin (M + 1)) = M + 1 := Fintype.card_fin _
  have hCpos : (0 : ℝ) < (M.choose q : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hid := dilutedPressure_cavity_identity (ι := Fin (M + 1)) (p := q + 1) (by omega)
    (by rw [hcardι]; omega) θ ν Sθ hSint hθ hθm' a γ
  have hratio : (γ : ℝ) * ((Fintype.card (Fin (M + 1)) : ℝ) - ((q + 1 : ℕ) : ℝ)) /
      ((Fintype.card (Fin (M + 1)) : ℝ) - 1) = γm := by
    rw [hγm, hcardι]; push_cast; congr 1 <;> ring
  rw [hratio, dilutedPressure_eq_fin θ ν _ hcard, hcard, hcardι] at hid
  have hrate : ((γ : ℝ) / (((M + 1 - 1).choose (q + 1 - 1) : ℕ) : ℝ)).toNNReal = lam := by
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← hlamγ, mul_div_cancel_right₀ _ hCpos.ne',
      Real.toNNReal_coe]
  rw [hrate] at hid
  rw [integral_congr_ae (ae_of_all _ fun ω =>
    log_cavity_sum_eq_log_integral_cavityObservable (q + 1) θ a ω)] at hid
  have hlog2 : log (Fintype.card ℤˣ : ℝ) = log 2 := by simp
  rw [hlog2] at hid
  have hΛ : (Fintype.card {I : {I : Finset (Fin (M + 1)) // I.card = q + 1} //
      ¬ Disjoint I.1 ({a} : Finset (Fin (M + 1)))} : ℝ≥0) * lam = γ := by
    rw [card_clause_not_disjoint_singleton q a]
    apply NNReal.coe_injective
    simpa [mul_comm] using hlamγ
  have hdiff : |(γ : ℝ) - γm| * Fintype.card {j : Fin (M + 1) // j ∉ ({a} : Finset (Fin (M + 1)))} ≤
      γ * q := by
    rw [hcard, hγm]
    have : (γ : ℝ) - γ * ((M : ℝ) - q) / M = γ * q / M := by field_simp; ring
    rw [this, abs_of_nonneg (by have : (0 : ℝ) ≤ γ := γ.2; positivity)]
    exact le_of_eq (by field_simp)
  have : Nonempty {j : Fin (M + 1) // j ∉ ({a} : Finset (Fin (M + 1)))} :=
    ⟨⟨Fin.castSucc ⟨0, by omega⟩, by simp [ha, Fin.ext_iff]; omega⟩⟩
  have hA := abs_integral_cavity_sub_le (ι := Fin (M + 1)) (a := a) hq hθm hSm hθ hU
    (γ := γ) (γm := γm) h632 h632m hK₀ hK₁ hγm₀ (by rw [hcard]; exact hC) lam
    (by rw [hcard]; exact hlamm) hΛ hdiff (fun k => by rw [hcard]; exact hcost k) hμm hμ hfixm
    hfix
  rw [hcard, ← integral_cavityLogMean_eq] at hA
  have key := abs_le.1 hA
  refine abs_le.2 ⟨?_, ?_⟩
  · push_cast at hid ⊢
    linarith [key.1, key.2]
  · push_cast at hid ⊢
    linarith [key.1, key.2]

/-- **The clause rates before and after the removal of a site.** For `lam C(M, q) = γ` the clauses
of the system on `M` sites carry the rate `lam`, and `lam C(M - 1, q) = γ (M - q) / M` is the rate
`γ_-` of the clauses of the system obtained by removing one of `M + 1` sites, as `C(M, q) (M - q) =
M C(M - 1, q)`. -/
theorem exists_rate_mul_choose_eq (q : ℕ) (γ : ℝ≥0) {M : ℕ} (hM : q + 2 ≤ M) :
    ∃ lam : ℝ≥0, (lam : ℝ) * (M.choose q : ℕ) = γ ∧
      (lam : ℝ) * ((M - 1).choose q : ℕ) = γ * ((M : ℝ) - q) / M := by
  have hCpos : (0 : ℝ) < (M.choose q : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨lam, hl⟩ : ∃ lam : ℝ≥0, (lam : ℝ) = γ / (M.choose q : ℕ) :=
    ⟨_, Real.coe_toNNReal _ (by have : (0 : ℝ) ≤ γ := γ.2; positivity)⟩
  have hlamγ : (lam : ℝ) * (M.choose q : ℕ) = γ := by rw [hl]; field_simp
  refine ⟨lam, hlamγ, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have h := Nat.cast_choose_mul_succ_eq (R := ℝ) (n := n) (k := q) (by omega)
  rw [← hlamγ]
  simp only [Nat.add_sub_cancel] at *
  field_simp
  push_cast
  linear_combination (lam : ℝ) * h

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

/-- The mixed-rate cavity estimate (6.107) and the same-rate increment after adding (6.108).
Both use the weighted collision estimate for the cavity cloud. -/
theorem exists_uniform_dilutedPressure_cavity_and_increment_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    {γ₀ : ℝ} (h610 : 16 * γ₀ * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1) {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁)
    (hcost : ∀ (N k : ℕ) (γ : ℝ≥0), (γ : ℝ) ≤ γ₀ → q + 1 ≤ N →
      replicaSymmetricCost θ ν γ N k ≤ K₁ * (k : ℝ) ^ 3 / N)
    (μ : ℝ≥0 → Measure ℝ) (hμp : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → IsProbabilityMeasure (μ t))
    (hμ : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → μ t (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → dilutedFieldOperator θ ν t (μ t) = μ t)
    (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ≥0, 0 < γ → (γ : ℝ) ≤ γ₀ → ∀ M : ℕ, q + 2 ≤ M →
      (|((M + 1 : ℕ) : ℝ) * dilutedPressure (Fin (M + 1)) (q + 1) θ ν γ -
          M * dilutedPressure (Fin M) (q + 1) θ ν (γ * ((M : ℝ) - q) / M) - log 2 -
          ∫ m, ∫ z, log (termsCavityAverage (F := Fin m) (fun j => (z j).1)
            fun i => (z i.1).2 i.2) ∂Measure.pi (fun _ : Fin m =>
              (ν.map θ).prod (Measure.pi fun _ : Fin q => μ γ)) ∂poissonMeasure γ| ≤ C / M) ∧
      |((M + 1 : ℕ) : ℝ) * dilutedPressure (Fin (M + 1)) (q + 1) θ ν γ -
          M * dilutedPressure (Fin M) (q + 1) θ ν γ - dilutedPressureFormula θ ν γ (μ γ)| ≤
        C / M := by
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hU2 : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν :=
    integrable_mul_exp_mul_of_le hSm.aemeasurable (ae_of_all _ hS0) (by norm_num) hU
  have hE : Integrable (fun t => exp (2 * Sθ t)) ν :=
    integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) 2 hU2
  have hSint : Integrable Sθ ν :=
    integrable_of_integrable_exp_mul hSm.aemeasurable (ae_of_all _ hS0) two_pos hE
  have h632 : ∀ t : ℝ≥0, (t : ℝ) ≤ γ₀ → 4 * (t : ℝ) * ((q : ℝ) + 1) *
      ∫ x, Sθ x * exp (2 * Sθ x) ∂ν ≤ 1 := fun t ht =>
    four_mul_integral_mul_exp_two_le_one hS0 hU ht t.2 h610
  set K₀ : ℝ := max 1 (4 * (q + 1 : ℕ) * γ₀ * ((q + 1 : ℕ) * (1 + γ₀) + 1)) with hK₀def
  have hK₀ : 0 ≤ K₀ := (zero_le_one).trans (le_max_left _ _)
  set E2 : ℝ := ∫ x, exp (2 * Sθ x) ∂ν with hE2
  set K₁' : ℝ := K₁ * ((q + 1 : ℕ) : ℝ) ^ 3 with hK₁'
  have hcost' : ∀ (N : ℕ) (γ : ℝ≥0), (γ : ℝ) ≤ γ₀ → q + 2 ≤ N →
      replicaSymmetricCost θ ν γ N (q + 1) ≤ K₁' / N := fun N γ hγ hN => by
    have := hcost N (q + 1) γ hγ (by omega)
    simpa [hK₁', Nat.cast_add] using this
  have hE20 : 0 ≤ E2 := integral_nonneg fun x => (exp_pos _).le
  have hK₁'0 : 0 ≤ K₁' := mul_nonneg hK₁ (by positivity)
  set g : ℝ := max γ₀ 0
  have hg0 : 0 ≤ g := le_max_right _ _
  set A1 : ℝ := 6 * (q : ℝ) ^ 3 * (4 * K₀ + 2 * K₁ + 8 * g) * exp (g * (exp 1 * E2 - 1)) with hA1
  set A2 : ℝ := (1 + 2 ^ (q + 1)) * (∫ t, Sθ t ∂ν) *
    (g * (q * g + g ^ 2 + q ^ 2 * g ^ 2 + q ^ 2 * g)) with hA2
  set A3 : ℝ := g * q * (((q + 1 : ℕ) : ℝ)⁻¹ * ((2 * (q + 1) * (q + 2) * K₀ + 2 * K₁') * E2) +
    8 * E2 * (g * q)) with hA3
  have hA10 : 0 ≤ A1 := by positivity
  have hA30 : 0 ≤ A3 := by positivity
  have hA20 : 0 ≤ A2 := by
    have : 0 ≤ ∫ t, Sθ t ∂ν := integral_nonneg hS0
    positivity
  refine ⟨A1 + A2 + A3, by positivity, ?_⟩
  intro γ hγ0 hγ M hM
  have hγg : (γ : ℝ) ≤ g := hγ.trans (le_max_left _ _)
  have hMr : (q : ℝ) + 2 ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  obtain ⟨lam, hlamγ, hlamm⟩ := exists_rate_mul_choose_eq q γ hM
  set γm : ℝ≥0 := ((γ : ℝ) * ((M : ℝ) - q) / M).toNNReal with hγmdef
  have hMq : (0 : ℝ) < (M : ℝ) - q := by linarith
  have hγm : (γm : ℝ) = γ * ((M : ℝ) - q) / M :=
    Real.coe_toNNReal _ (by have : (0 : ℝ) ≤ γ := γ.2; positivity)
  have hγm0 : 0 < γm := by
    have : (0 : ℝ) < γm := by rw [hγm]; have : (0 : ℝ) < γ := hγ0; positivity
    exact_mod_cast this
  have hγmγ : (γm : ℝ) ≤ γ := by
    rw [hγm, div_le_iff₀ hM0]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg q)) γ.2
  have hpm := hμp γm hγm0 (hγmγ.trans hγ)
  have hpγ := hμp γ hγ0 hγ
  have hPC : DilutedPropertyC.{0, 0} (q + 1) θ ν (uniformOn (Set.univ : Set ℤˣ)) M γ₀ K₀ K₀ :=
    dilutedPropertyC_of_sixteen_mul_le_one.{0, 0} (q + 1) hθm hSm hθ ν hU
      (uniformOn (Set.univ : Set ℤˣ)) h610 M
  have hA := abs_dilutedPressure_cavity_sub_le hq hθm hSm hθ hU (h632 γ hγ)
    (h632 γm (hγmγ.trans hγ)) hK₀ hK₁ (hγmγ.trans hγ) hM hPC hγm hlamγ (hlamm.trans hγm.symm)
    (fun k => hcost M k γm (hγmγ.trans hγ) (by omega)) (hμ γm hγm0 (hγmγ.trans hγ))
    (hμ γ hγ0 hγ) (hfix γm hγm0 (hγmγ.trans hγ)) (hfix γ hγ0 hγ)
  have hQ := abs_integral_cavityLogMean_sub_pressureTerm_le (ι := Fin (M + 1)) (θ := θ)
    (Sθ := Sθ) hq hθm hSm hθ ν hperm hE (Fin.last M) (by rw [Fintype.card_fin]; omega) lam γ
    (by simpa using hlamγ) (μ γ) (hμ γ hγ0 hγ)
  have hB := abs_sub_dilutedPressure_increment_le hθm hSm hθ hU h610 hcost' μ hμp hμ hfix hq hγ0
    hγ hM
  rw [← hγm] at hB
  have hE21 : 1 ≤ E2 := one_le_integral_exp_mul (by norm_num) (ae_of_all _ hS0) hE
  have hSmean : 0 ≤ ∫ t, Sθ t ∂ν := integral_nonneg hS0
  have hEexp : 0 ≤ exp 1 * E2 - 1 := sub_nonneg.2 (by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ exp 1 * E2 := by gcongr; exact one_le_exp zero_le_one)
  have hA' : _ ≤ A1 / (M : ℝ) := hA.trans (by
    dsimp [A1]
    rw [← hE2]
    gcongr)
  have hQ' : _ ≤ A2 / (M : ℝ) := hQ.trans (by
    simp only [Fintype.card_fin, Nat.add_sub_cancel, hA2]
    rw [← mul_assoc]
    gcongr)
  have hB' : _ ≤ A3 / (M : ℝ) := hB.trans (by
    rw [hA3, ← hE2, ← hK₀def]
    gcongr)
  have hAl := abs_le.1 hA'
  have hQl := abs_le.1 hQ'
  have hBl := abs_le.1 hB'
  have hsum : (A1 + A2 + A3) / (M : ℝ) = A1 / M + A2 / M + A3 / M := by ring
  have h3 : 0 ≤ A3 / (M : ℝ) := by positivity
  rw [hsum]
  constructor
  · rw [← hγm]
    apply abs_le.2
    push_cast at hAl hQl ⊢
    exact ⟨by linarith [hAl.1, hQl.1], by linarith [hAl.2, hQl.2]⟩
  · rw [dilutedPressureFormula]
    apply abs_le.2
    push_cast at hAl hQl hBl ⊢
    exact ⟨by linarith [hAl.1, hQl.1, hBl.1], by linarith [hAl.2, hQl.2, hBl.2]⟩


/-- Specialization of the mixed-rate and same-rate bounds to one rate. -/
theorem exists_dilutedPressure_cavity_and_increment_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    {γ₀ : ℝ} (h610 : 16 * γ₀ * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1) {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁)
    (hcost : ∀ (N k : ℕ) (γ : ℝ≥0), (γ : ℝ) ≤ γ₀ → q + 1 ≤ N →
      replicaSymmetricCost θ ν γ N k ≤ K₁ * (k : ℝ) ^ 3 / N)
    (μ : ℝ≥0 → Measure ℝ) (hμp : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → IsProbabilityMeasure (μ t))
    (hμ : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → μ t (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → dilutedFieldOperator θ ν t (μ t) = μ t)
    (hq : 1 ≤ q) {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ : (γ : ℝ) ≤ γ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, q + 2 ≤ M →
      (|((M + 1 : ℕ) : ℝ) * dilutedPressure (Fin (M + 1)) (q + 1) θ ν γ -
          M * dilutedPressure (Fin M) (q + 1) θ ν (γ * ((M : ℝ) - q) / M) - log 2 -
          ∫ m, ∫ z, log (termsCavityAverage (F := Fin m) (fun j => (z j).1)
            fun i => (z i.1).2 i.2) ∂Measure.pi (fun _ : Fin m =>
              (ν.map θ).prod (Measure.pi fun _ : Fin q => μ γ)) ∂poissonMeasure γ| ≤ C / M) ∧
      |((M + 1 : ℕ) : ℝ) * dilutedPressure (Fin (M + 1)) (q + 1) θ ν γ -
          M * dilutedPressure (Fin M) (q + 1) θ ν γ - dilutedPressureFormula θ ν γ (μ γ)| ≤
        C / M := by
  obtain ⟨C, hC0, hC⟩ := exists_uniform_dilutedPressure_cavity_and_increment_le hθm hSm hθ hU
    hperm h610 hK₁ hcost μ hμp hμ hfix hq
  exact ⟨C, hC0, hC γ hγ0 hγ⟩

/-- The same-rate cavity increment with the square-root bound used by the telescoping proof. -/
theorem exists_abs_sub_dilutedPressureFormula_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    {γ₀ : ℝ} (h610 : 16 * γ₀ * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1) {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁)
    (hcost : ∀ (N k : ℕ) (γ : ℝ≥0), (γ : ℝ) ≤ γ₀ → q + 1 ≤ N →
      replicaSymmetricCost θ ν γ N k ≤ K₁ * (k : ℝ) ^ 3 / N)
    (μ : ℝ≥0 → Measure ℝ) (hμp : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → IsProbabilityMeasure (μ t))
    (hμ : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → μ t (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → dilutedFieldOperator θ ν t (μ t) = μ t)
    (hq : 1 ≤ q) {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ : (γ : ℝ) ≤ γ₀) :
    ∃ C : ℝ, ∀ M : ℕ, q + 2 ≤ M →
      |((M + 1 : ℕ) : ℝ) * dilutedPressure (Fin (M + 1)) (q + 1) θ ν γ -
          M * dilutedPressure (Fin M) (q + 1) θ ν γ - dilutedPressureFormula θ ν γ (μ γ)| ≤
        C / √M := by
  obtain ⟨C, hC0, hC⟩ := exists_dilutedPressure_cavity_and_increment_le hθm hSm hθ hU hperm h610 hK₁ hcost μ hμp hμ hfix hq hγ0 hγ
  refine ⟨C, fun M hM => (hC M hM).2.trans ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM1
  exact div_le_div_of_nonneg_left hC0 (Real.sqrt_pos.2 hM0)
    (Real.sqrt_le_iff.2 ⟨hM0.le, by nlinarith⟩)

end SpinGlasses
