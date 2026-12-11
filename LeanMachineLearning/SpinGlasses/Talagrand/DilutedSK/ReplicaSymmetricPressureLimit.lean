/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PressureDerivativeComparison
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.ApproximateDerivativeLimit

/-!
# The limit of the free energy and its rate `K / N` (Talagrand's Theorem 6.4.13)

From Lemma 6.4.12 (the derivatives `p_N'` are within `K / N` of `(1/p) E log ⟨exp θ⟩_X`, `X`
i.i.d. `μ_t`), the equality `p_N(0) = log |S|` and the continuity of `p_N` at `0`, the free energies
`p_N(γ)` form a Cauchy sequence with `|p_N(γ) - p_M(γ)| ≤ γ K (1/N + 1/M)`: their limit exists and
`|p_N(γ) - lim| ≤ γ K / N`. The identification of the limit with the pressure `p(γ)` of (6.105)
is Theorem 6.4.8, which needs the estimate (6.115) and is not proved here.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {q : ℕ}

/-- **Theorem 6.4.13, existence of the limit and the rate `K / N`.** Under (6.62), Theorem 6.4.1 for
`p = q + 1` sites in the form `replicaSymmetricCost ≤ K₁ / N` (`hcost`, available under (6.66) from
`exists_replicaSymmetricCost_le_div`) and fixed points `μ_t` of `T_t` on `[-1, 1]` for `0 < t ≤ γ₀`,
the free energies `p_N(γ)` of the `N`-site systems converge for every `γ ≤ γ₀`, and
`|p_N(γ) - lim| ≤ γ K₂ / N` for `N ≥ p + 1`, with `K₂ = (2 p (p + 1) K₀ + 2 K₁) ∫ e^{2 S_θ} dν / p`
and `K₀` the constant of Theorem 6.2.2. -/
theorem exists_tendsto_dilutedPressure_abs_sub_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) {γ₀ : ℝ}
    (h610 : 16 * γ₀ * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1) {K₁ : ℝ}
    (hcost : ∀ (N : ℕ) (γ : ℝ≥0), (γ : ℝ) ≤ γ₀ → q + 2 ≤ N →
      replicaSymmetricCost θ ν γ N (q + 1) ≤ K₁ / N)
    (μ : ℝ≥0 → Measure ℝ) (hμp : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → IsProbabilityMeasure (μ t))
    (hμ : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → μ t (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ γ₀ → dilutedFieldOperator θ ν t (μ t) = μ t)
    {γ : ℝ≥0} (hγ : (γ : ℝ) ≤ γ₀) :
    ∃ P : ℝ, Tendsto (fun N : ℕ => dilutedPressure (Fin N) (q + 1) θ ν γ) atTop (𝓝 P) ∧
      ∀ N : ℕ, q + 2 ≤ N → |dilutedPressure (Fin N) (q + 1) θ ν γ - P| ≤
        γ * (((q + 1 : ℕ) : ℝ)⁻¹ * ((2 * (q + 1) * (q + 2) *
          max 1 (4 * (q + 1 : ℕ) * γ₀ * ((q + 1 : ℕ) * (1 + γ₀) + 1)) + 2 * K₁) *
          ∫ x, exp (2 * Sθ x) ∂ν)) / N := by
  classical
  set E2 : ℝ := ∫ x, exp (2 * Sθ x) ∂ν with hE2
  set Kx : ℝ := ((q + 1 : ℕ) : ℝ)⁻¹ * ((2 * (q + 1) * (q + 2) *
    max 1 (4 * (q + 1 : ℕ) * γ₀ * ((q + 1 : ℕ) * (1 + γ₀) + 1)) + 2 * K₁) * E2) with hKx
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
  set f : ℕ → ℝ → ℝ := fun n t => dilutedPressure (Fin (n + (q + 2))) (q + 1) θ ν t with hf
  set h : ℝ → ℝ := fun t => ((q + 1 : ℕ) : ℝ)⁻¹ * ∫ x, ∫ y : Fin (q + 1) → ℝ,
    log (∑ s : Fin (q + 1) → ℤˣ, (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
      ∂Measure.pi (fun _ : Fin (q + 1) => μ t.toNNReal) ∂ν with hh
  set ε : ℕ → ℝ := fun n => Kx / ((n + (q + 2) : ℕ) : ℝ) with hε
  have hcard : ∀ n : ℕ, Fintype.card (Fin (n + (q + 2))) = n + (q + 2) := fun n =>
    Fintype.card_fin _
  have hqN : ∀ n : ℕ, q + 1 ≤ Fintype.card (Fin (n + (q + 2))) := fun n => by rw [hcard]; omega
  obtain ⟨P, hP, hPb⟩ := exists_tendsto_norm_sub_le_of_norm_deriv_sub_le (l := atTop) (f := f)
    (h := h) (ε := ε) (γ := (γ : ℝ)) γ.2 (fun n => (continuousOn_dilutedPressure θ (by omega)
      (hqN n) ν Sθ hSint hθ hθm').mono (fun t ht => ht.1)) (fun n t ht => by
        have htpos : (0 : ℝ≥0) < t.toNNReal := by simpa using ht.1
        have ht' : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.1.le
        have htγ : (t.toNNReal : ℝ) ≤ γ₀ := by rw [ht']; exact ht.2.le.trans hγ
        have := hμp _ htpos htγ
        obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_dilutedPressure_sub_le (ι := Fin (n + (q + 2)))
          hθm hSm hθ hU h610 (hqN n) htpos htγ (hμ _ htpos htγ) (hfix _ htpos htγ)
          (K₁ := K₁) (by simpa [hcard] using hcost (n + (q + 2)) t.toNNReal htγ (by omega))
        rw [ht'] at hd
        refine ⟨d, hd, ?_⟩
        have hc : ((Fintype.card (Fin (n + (q + 2))) : ℕ) : ℝ) = ((n + (q + 2) : ℕ) : ℝ) := by
          rw [hcard]
        rw [hc] at hdb
        rw [Real.norm_eq_abs]
        refine hdb.trans (le_of_eq ?_)
        simp only [hε, hKx]
        ring)
    (fun n m => by
      simp only [hf]
      rw [dilutedPressure_zero θ ν (by rw [hcard]; omega), dilutedPressure_zero θ ν
        (by rw [hcard]; omega)])
    (by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (q + 2)))
  refine ⟨P, (tendsto_add_atTop_iff_nat (f := fun N : ℕ =>
    dilutedPressure (Fin N) (q + 1) θ ν γ) (q + 2)).1 hP, fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + (q + 2) := ⟨N - (q + 2), by omega⟩
  have := hPb n
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  simp only [hε]
  ring

end SpinGlasses
