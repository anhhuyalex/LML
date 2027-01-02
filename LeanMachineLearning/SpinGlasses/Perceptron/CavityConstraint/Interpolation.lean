/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AbsoluteMaximumTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.OneSiteField

/-!
# The interpolating system of the cavity in `M` on the discrete cube

The Gibbs weight of a configuration in the system `smartPathEnergy` is the product of the field on
the last spin and of the average over the auxiliary Gaussian variables `ξ` of the Boltzmann factors
of the constraints. On a configuration whose other spins satisfy all constraints with a margin of
two, that average is close to one. Hence two independent configurations are not much more
concentrated than two uniform ones (Talagrand, *Mean Field Models for Spin Glasses*, Volume II,
Lemma 9.3.9 and Proposition 9.3.10).
-/

public section

open MeasureTheory ProbabilityTheory Real Finset

namespace SpinGlasses

variable {N M : ℕ} {u : ℝ → ℝ} {t τ : ℝ} {ω : SmartPathDisorder N M}

/-- If the spins other than the last one satisfy a constraint with a margin of two and the
Gaussian variables of that constraint are at most `√(N + 1)`, then the interpolating field
satisfies it. -/
theorem le_smartPathField (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : SmartPathState N M} {k : Fin M}
    (hg : |ω.1.2 k| ≤ √(N + 1 : ℕ)) (hξ : |x.2 k| ≤ √(N + 1 : ℕ))
    (hS : τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1.1 i : ℤ) : ℝ)) :
    τ ≤ smartPathField t ω x k := by
  have hb {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : |a| ≤ √(N + 1 : ℕ)) :
      |√(s / (N + 1)) * a| ≤ 1 := by
    have hN : (0 : ℝ) < √(N + 1 : ℕ) := Real.sqrt_pos.2 (by positivity)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hs0,
      show ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) by push_cast; rfl, div_mul_eq_mul_div,
      div_le_one hN]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 hs1)).trans ha
  have h1 : |√(t / (N + 1)) * ω.1.2 k * ((x.1.2 : ℤ) : ℝ)| ≤ 1 := by
    rcases Int.units_eq_one_or x.1.2 with h | h <;> simpa [h] using hb ht0 ht1 hg
  have h2 := hb (s := 1 - t) (by linarith) (by linarith) hξ
  rw [smartPathField_eq, smartPathFieldNoAux_eq]
  linarith [(abs_le.1 h1).1, (abs_le.1 h2).1]

/-- **The average over the auxiliary variables is close to one on good configurations**
(Talagrand, Volume II, Lemma 9.3.9). -/
theorem one_sub_le_integral_exp_sum_smartPathField (hu : Measurable u) (hu0 : ∀ y, u y ≤ 0)
    (huτ : ∀ y, τ ≤ y → u y = 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hg : ∀ k, |ω.1.2 k| ≤ √(N + 1 : ℕ)) (σ : PerceptronSpin N)
    (hS : ∀ k, τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ.1 i : ℤ) : ℝ)) :
    1 - M * exp (-((N + 1 : ℕ) / 2)) ≤
      ∫ ξ, exp (∑ k, u (smartPathField t ω (σ, ξ) k))
        ∂Measure.pi fun _ : Fin M => gaussianReal 0 1 := by
  set γ := Measure.pi fun _ : Fin M => gaussianReal 0 1
  set E : Set (Fin M → ℝ) := {ξ | ∃ k, √(N + 1 : ℕ) ≤ |ξ k|} with hE
  have hEm : MeasurableSet E := by
    rw [show E = ⋃ k, {ξ | √(N + 1 : ℕ) ≤ |ξ k|} by ext; simp [hE]]
    exact .iUnion fun k => measurableSet_le measurable_const (by fun_prop)
  have htail : γ.real E ≤ M * exp (-((N + 1 : ℕ) / 2)) := by
    have h := measureReal_pi_gaussianReal_exists_le_abs_sub_le (fun _ : Fin M => 0) (fun _ => 1)
      (Real.sqrt_nonneg (N + 1 : ℕ))
    simpa only [sub_zero, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (N + 1)), NNReal.coe_one,
      mul_one, neg_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hint : Integrable (fun ξ => exp (∑ k, u (smartPathField t ω (σ, ξ) k))) γ := by
    have hm : Measurable fun ξ : Fin M → ℝ => exp (∑ k, u (smartPathField t ω (σ, ξ) k)) := by
      simp only [smartPathField_eq, smartPathFieldNoAux_eq]
      fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact sum_nonpos fun k _ => hu0 _
  have hind : ∫ ξ, Eᶜ.indicator 1 ξ ∂γ ≤ ∫ ξ, exp (∑ k, u (smartPathField t ω (σ, ξ) k)) ∂γ := by
    refine integral_mono ((integrable_const 1).indicator hEm.compl) hint fun ξ => ?_
    by_cases hξ : ξ ∈ Eᶜ
    swap
    · rw [Set.indicator_of_notMem hξ]
      exact (exp_pos _).le
    rw [Set.indicator_of_mem hξ]
    have h0 : ∑ k, u (smartPathField t ω (σ, ξ) k) = 0 := sum_eq_zero fun k _ => by
      refine huτ _ (le_smartPathField ht0 ht1 (hg k) (le_of_lt (lt_of_not_ge fun h => ?_)) (hS k))
      exact hξ ⟨k, h⟩
    rw [h0, exp_zero, Pi.one_apply]
  rw [integral_indicator_one hEm.compl, probReal_compl_eq_one_sub hEm] at hind
  linarith

/-- **Pairs of configurations of the interpolating system** (Talagrand, Volume II, Lemma 9.3.9 and
Proposition 9.3.10). Let all spin configurations in `A` satisfy all constraints with a margin of
two. Then the Gibbs weight of the pairs whose spins other than the last one lie in `Q`, relative to
the square of the partition function, is at most `4 |Q| / |A|²`. -/
theorem sum_smartPath_weight_mul_card_sq_le (hu : Measurable u) (hu0 : ∀ y, u y ≤ 0)
    (huτ : ∀ y, τ ≤ y → u y = 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hg : ∀ k, |ω.1.2 k| ≤ √(N + 1 : ℕ)) (hM : M * exp (-((N + 1 : ℕ) / 2)) ≤ 1 / 2)
    (A : Finset (Fin N → ℤˣ))
    (hA : ∀ σ ∈ A, ∀ k, τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ i : ℤ) : ℝ))
    (Q : Finset ((Fin N → ℤˣ) × (Fin N → ℤˣ))) :
    let W : PerceptronSpin N → ℝ := fun σ =>
      (∫ ξ, exp (∑ k, u (smartPathField t ω (σ, ξ) k))
        ∂Measure.pi fun _ : Fin M => gaussianReal 0 1) *
      exp (√(1 - t) * ω.2 * ((σ.2 : ℤ) : ℝ))
    (∑ p ∈ univ.filter (fun p : PerceptronSpin N × PerceptronSpin N => (p.1.1, p.2.1) ∈ Q),
        W p.1 * W p.2) * (A.card : ℝ) ^ 2 ≤ 4 * Q.card * (∑ σ, W σ) ^ 2 := by
  intro W
  set B := univ.filter fun p : PerceptronSpin N × PerceptronSpin N => (p.1.1, p.2.1) ∈ Q with hB
  have hBc : B.card = 4 * Q.card := by
    rw [show B = (Q ×ˢ (univ : Finset (ℤˣ × ℤˣ))).map
        (Equiv.prodProdProdComm _ _ _ _).toEmbedding by
      ext p
      simp [hB, Finset.mem_map_equiv, Equiv.prodProdProdComm_symm],
      card_map, card_product, card_univ, Fintype.card_prod, Fintype.card_units_int, mul_comm]
  have h := sum_mul_mul_card_sq_le (α := PerceptronSpin N) (g := Prod.map id fun e => -e)
    (ε := Prod.snd) (A := A ×ˢ univ) (B := B) (c := 1 / 2)
    (w := fun σ => ∫ ξ, exp (∑ k, u (smartPathField t ω (σ, ξ) k))
      ∂Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (Function.Involutive.prodMap (fun _ => rfl) neg_involutive) (fun _ => rfl)
    (fun σ => integral_nonneg fun _ => (exp_pos _).le)
    (fun σ => by
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
        (integrable_const (1 : ℝ)) (ae_of_all _ fun ξ => ?_)).trans (by simp)
      exact exp_le_one_iff.2 (sum_nonpos fun k _ => hu0 _))
    (by norm_num)
    (fun σ hσ => (by linarith : (1 : ℝ) / 2 ≤ 1 - M * exp (-((N + 1 : ℕ) / 2))).trans
      (one_sub_le_integral_exp_sum_smartPathField hu hu0 huτ ht0 ht1 hg σ
        (hA _ (mem_product.1 hσ).1)))
    (fun σ hσ => mem_product.2 ⟨(mem_product.1 hσ).1, mem_univ _⟩)
    (fun p hp => by simpa [hB] using hp)
    (fun p hp => by simpa [hB] using hp) (√(1 - t) * ω.2)
  rw [hBc, card_product, card_univ, Fintype.card_units_int] at h
  rw [show (1 / 2 : ℝ) * ((A.card * 2 : ℕ) : ℝ) = A.card by push_cast; ring] at h
  exact_mod_cast h

end SpinGlasses
