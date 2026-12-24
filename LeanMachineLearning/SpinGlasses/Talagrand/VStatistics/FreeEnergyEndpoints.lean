/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureZero

/-!
# Endpoint pressures of the V-statistics model

Talagrand (5.88), (5.89) at `M = 0`, and (5.103), also at a nearby density (`abs_pStar_one_sub_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.StdGaussianNotation

namespace SpinGlasses

/-- **The endpoint `M = 0` of (5.89), `p*_{N,0} = 0`.** With no constraints, the auxiliary
pressure vanishes. -/
theorem pStar_zero (N : ℕ) (u : ℝ → ℝ → ℝ) (q : ℝ) : pStar[N, 0, u, q] = 0 := by
  simp [pairFieldEnergy_def]

/-- **Talagrand (5.103).** At `q = 1` the auxiliary field is entirely quenched. Each pair
contains two distinct Gaussian coordinates, so its expectation is against the product law.
The number of ordered distinct pairs is written as `M * (M - 1)` in `ℕ`, including `M = 0`.
Only integrability of `u` under that two-coordinate law is needed. -/
theorem pStar_one {N M : ℕ} {u : ℝ → ℝ → ℝ}
    (hu : Integrable (Function.uncurry u) (Measure.prod γ γ)) :
    pStar[N, M, u, 1] = (↑(M * (M - 1)) : ℝ) / (2 * ((N : ℝ) + 1) ^ 2) *
      ∫ p, u p.1 p.2 ∂(Measure.prod γ γ) := by
  let c := 1 / ((N : ℝ) + 1)
  let P := Measure.pi fun _ : Fin M => γ
  have h : pStar[N, M, u, 1] = c * ∫ z, pairFieldEnergy c u z ∂P := by
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, add_zero,
      integral_const, probReal_univ, one_smul, Real.log_exp, c]
  rw [h]
  simp only [pairFieldEnergy_def, integral_const_mul]
  have hs := integral_sum_sum_erase_pi_pair (univ : Finset (Fin M)) γ hu
  dsimp only [Function.uncurry] at hs
  rw [hs]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, c]
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **(5.103) at a nearby density.** If `|u| ≤ D` and `M/(N+1) ≤ α ≤ 2`, then `p*_{N,M}(1)` is
within `(2 (α - M/(N+1)) + 1/(N+1)) D` of `(α²/2) E u(z, z')`. -/
theorem abs_pStar_one_sub_le {N M : ℕ} {u : ℝ → ℝ → ℝ} {D α : ℝ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (hMα : (M : ℝ) / ((N : ℝ) + 1) ≤ α) (hα : α ≤ 2) :
    |pStar[N, M, u, 1] - α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ| ≤
      (2 * (α - (M : ℝ) / ((N : ℝ) + 1)) + 1 / ((N : ℝ) + 1)) * D := by
  have hint : Integrable (Function.uncurry u) (Measure.prod γ γ) :=
    integrable_of_measurable_bound hum fun p => hu p.1 p.2
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (M : ℝ) / ((N : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcoef : (↑(M * (M - 1)) : ℝ) / (2 * ((N : ℝ) + 1) ^ 2) = β * (β - c) / 2 := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [hβ]
    rw [Nat.cast_mul, Nat.cast_sub hM, hβ, hc]
    push_cast
    field_simp
  have hprod : ∫ p, u p.1 p.2 ∂(Measure.prod γ γ) = ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ :=
    integral_prod (fun p : ℝ × ℝ => u p.1 p.2) hint
  rw [← hβ] at hMα ⊢
  have hone : pStar[N, M, u, 1] - α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ =
      (β * (β - c) / 2 - α ^ 2 / 2) * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ := by
    rw [pStar_one hint, hcoef, hprod, sub_mul]
  rw [hone, ← hc, abs_mul]
  have hαβ := sub_nonneg.2 hMα
  refine mul_le_mul ?_ (abs_integral_le_of_forall_abs_le γ fun z =>
    abs_integral_le_of_forall_abs_le γ fun z' => hu z z') (abs_nonneg _) (by positivity)
  rw [show β * (β - c) / 2 - α ^ 2 / 2 = -(((α - β) * (α + β) + β * c) / 2) by ring, abs_neg,
    abs_of_nonneg (by have := hβ0.trans hMα; positivity)]
  nlinarith [mul_nonneg hαβ (sub_nonneg.2 hα), mul_nonneg hαβ (sub_nonneg.2 (hMα.trans hα)),
    mul_le_mul_of_nonneg_right (hMα.trans hα) hc0]

/-- At `s = 1`, the interpolation is the original spin pressure. The auxiliary coordinates
have no effect at this endpoint, and symmetry converts the ordered pair sum to the book's sum
over increasing pairs. -/
theorem interpPressure_one {u : ℝ → ℝ → ℝ} (hsymm : ∀ x y, u x y = u y x)
    (N M : ℕ) (q r : ℝ) :
    interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 1 = pFree[N, M, u] := by
  simp only [interpPressure, interpDisorderLaw]
  congr 1
  let E (g : Fin M → Fin (N + 1) → ℝ) (σ : Fin (N + 1) → ℤˣ) := 1 / ((N : ℝ) + 1) *
      ∑ p : Fin M × Fin M with p.1 < p.2,
        u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g p.1 i * ((σ i : ℤ) : ℝ))
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g p.2 i * ((σ i : ℤ) : ℝ))
  let L (g : Fin M → Fin (N + 1) → ℝ) :=
    Real.log (∫ σ, Real.exp (E g σ) ∂Measure.count)
  have hstate (ω : InterpDisorder N M) (x : InterpState N M) :
      interpEnergy N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 1 ω x =
        E ω.1.1 x.1 := by
    simp [interpEnergy, interpField, pairFieldEnergy_eq_sum_lt _ hsymm, E]
  have hlog (ω : InterpDisorder N M) :
      Real.log (∫ x, Real.exp (interpEnergy N M
        (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 1 ω x) ∂interpBase N M) = L ω.1.1 := by
    simp_rw [hstate, interpBase, L]
    exact congrArg Real.log (integral_prod_fun_fst_of_isProbabilityMeasure
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)) (Measure.pi fun _ : Fin M => γ)
      (fun σ => Real.exp (E ω.1.1 σ)))
  simp_rw [hlog]
  let Pg := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ
  let P := Measure.pi fun _ : Fin M => γ
  let Q := Measure.pi fun _ : Fin (N + 1) => γ
  change (∫ ω : InterpDisorder N M, L ω.1.1 ∂((Pg.prod P).prod Q)) = ∫ g, L g ∂Pg
  rw [integral_prod_fun_fst_of_isProbabilityMeasure (Pg.prod P) Q (fun p => L p.1),
    integral_prod_fun_fst_of_isProbabilityMeasure Pg P L]

end SpinGlasses
