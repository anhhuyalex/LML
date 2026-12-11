/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FranzLeoneProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FranzLeoneSites

/-!
# The Franz-Leone bound (Talagrand, Theorem 6.5.1)

Under the product structure (6.117) of the clause term and the conditions (6.118)-(6.120) (in the
envelope form needed to expand the logarithm), the free energy per site of the diluted model with
clause counts `Po(l)`, `l C(N-1, p-1) = γ`, is at most
`V - (γ (p - 1) / p) E log ⟨exp θ⟩_X + 2 γ (∫ B) (p - 1) / N`,
where `V = siteFreeEnergy` is the free energy of one site with field counts `Po(γ)`
(`log 2 + E log ⟨Av ℰ_r⟩_X` in the book) and `B = ∑|θ| + ∑|U|`.

## Main declarations

* `SpinGlasses.franzLeone_free_energy_le`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal

namespace SpinGlasses

variable {ι S W : Type*} {p : ℕ} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype S] [Nonempty S]
  [MeasurableSpace W]

/-- **Theorem 6.5.1 (Franz-Leone bound).** With `p_N(γ)` the free energy per site of the
interpolation at `t = 1` (`N⁻¹ E log Z`, clause counts `Po(l)` per clause), `p_N(γ) ≤
V - (γ (p - 1) / p) E log ⟨exp θ⟩_X + 2 γ (∫ B) (p - 1) / N`. -/
theorem franzLeone_free_energy_le (hp : 0 < p) (Qab : Measure (ℝ × ℝ)) [IsProbabilityMeasure Qab]
    (Q : Measure W) [IsProbabilityMeasure Q]
    (f : W → S → ℝ) (m : W → ℝ) (j₀ : Fin p)
    (F : W → ℝ) (hA : ProductAssumptions (Qab.map Prod.snd) Q f m j₀ F)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab)
    {γ l : ℝ} (hγ : 0 < γ) (hl : l * ((Fintype.card ι - 1).choose (p - 1) : ℝ) = γ) :
    (Fintype.card ι : ℝ)⁻¹ * ∫ n, ∫ τ, log (∑ σ, exp (cloudEnergy
          (fun b j (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → (ℝ × ℝ) × (Fin p → W)) =>
            dilutedCloudTerm (productTheta f) (productSite f m j₀) b (τ (b, j))) n τ σ))
          ∂Measure.infinitePi (fun _ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ =>
            Qab.prod (Measure.pi fun _ : Fin p => Q))
        ∂Measure.pi (fun a : {I : Finset ι // I.card = p} ⊕ ι => poissonMeasure
          (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a +
            1 * Sum.elim (fun _ => l) (fun _ => -γ) a).toNNReal) ≤
      siteFreeEnergy (Qab.prod (Measure.pi fun _ : Fin p => Q))
          (productSite f m j₀) γ.toNNReal +
        (-(γ / p * (p - 1)) * (∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × (Fin p → W),
          log (1 + z.1 * ∏ j, m (z.2 j)) ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q)) +
          2 * γ * (∫ x, productBound f m j₀ x
            ∂Qab.prod (Measure.pi fun _ : Fin p => Q)) * (p - 1) /
            Fintype.card ι) := by
  set ν := Qab.prod (Measure.pi fun _ : Fin p => Q) with hν
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hum := measurable_productSite f m j₀ hA.measurable_f hA.measurable_m
  have hBi := integrable_productBound Qab Q f m j₀ F hA ha hla
  have hu : Integrable (fun x => ∑ s, |productSite f m j₀ x s|) ν := by
    refine Integrable.mono' hBi (Finset.measurable_sum _ fun s _ =>
      continuous_abs.measurable.comp (hum s)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)
  have h1 := integral_log_sum_exp_cloudEnergy_one_le_zero_add hp Qab Q f m j₀ F hA ha hla hγ hl
  have h0 := integral_log_sum_exp_cloudEnergy_zero (Λc := {I : Finset ι // I.card = p}) ν
    (productSite f m j₀) hum hu (dilutedCloudTerm (productTheta f) (productSite f m j₀))
    (fun i x σ => rfl) (γ := γ) (Sum.elim (fun _ => l) (fun _ => -γ))
  rw [h0] at h1
  have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hN.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul, ← mul_assoc,
    inv_mul_cancel₀ hN.ne', one_mul] at this
  exact this

end SpinGlasses
