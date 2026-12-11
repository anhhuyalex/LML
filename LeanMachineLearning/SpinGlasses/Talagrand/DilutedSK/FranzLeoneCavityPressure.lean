/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FranzLeoneModel
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ProductOfWeightedSums

/-!
# The pressure `p(γ, μ)` of Talagrand's (6.105) and Exercise 6.5.2

Spins `σ_i` are averaged against independent laws (`ν w` on `S`, the book's `⟨·⟩_X` for spins of
mean `X`), and the clause term of the product form (6.117) is
`exp θ(σ) = a (1 + b ∏_j f_{w_j}(σ_j))`. The `X`-average of `exp θ` with the last spin fixed to
`ε` is `exp U(ε)`, `U = productSite` of `FranzLeoneProduct.lean`, and for `r` independent clauses
`⟨ℰ_r(·, ε)⟩_X = exp ∑_{j < r} U_j(ε)` because the spins of different clauses are independent. This
turns the `U`-form `V = siteFreeEnergy` of the proof of Theorem 6.5.1 into the book's
`log |S| + E log ⟨Av ℰ_r⟩_X`.

## Main declarations

* `SpinGlasses.sum_prod_mul_exp_productTheta`: `⟨exp θ⟩_X = a (1 + b ∏_j m_j)`.
* `SpinGlasses.sum_prod_mul_exp_productTheta_update`: `⟨exp θ(·, ε)⟩_X = exp U(ε)`.
* `SpinGlasses.sum_prod_mul_exp_sum_productTheta_update`: the same for `r` independent clauses.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.105), Exercise 6.5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal

namespace SpinGlasses

variable {S W : Type*} {p : ℕ} [Fintype S]

/-- **`⟨exp θ⟩_X = a (1 + b ∏_j m_j)`** with `m_w = ⟨f_w⟩_X`: the average of the clause term (6.117)
over independent spins with laws `ν (w j)`. -/
theorem sum_prod_mul_exp_productTheta (f : W → S → ℝ) (ν : W → S → ℝ)
    (hν1 : ∀ w, ∑ s, ν w s = 1) (x : (ℝ × ℝ) × (Fin p → W)) (ha : 0 < x.1.1)
    (hθ : ∀ s : Fin p → S, 0 < 1 + x.1.2 * ∏ j, f (x.2 j) (s j)) :
    ∑ σ : Fin p → S, (∏ j, ν (x.2 j) (σ j)) * exp (productTheta f x σ) =
      x.1.1 * (1 + x.1.2 * ∏ j, ∑ s, ν (x.2 j) s * f (x.2 j) s) := by
  classical
  have hexp : ∀ σ : Fin p → S, exp (productTheta f x σ) =
      x.1.1 * (1 + x.1.2 * ∏ j, f (x.2 j) (σ j)) := fun σ =>
    Real.exp_log (mul_pos ha (hθ σ))
  simp_rw [hexp, mul_left_comm _ x.1.1, ← mul_sum]
  rw [Finset.sum_prod_weights_mul_one_add_mul_prod (fun j s => ν (x.2 j) s)
    (fun j s => f (x.2 j) s) (fun j => hν1 _) x.1.2]

/-- **`⟨exp θ(·, ε)⟩_X = exp U(ε)`** with the spin `j₀` fixed to `ε` and the other spins averaged:
the average of the clause term with `m_w = ⟨f_w⟩_X`, is the exponential of the site term
`productSite`. -/
theorem sum_prod_mul_exp_productTheta_update (f : W → S → ℝ) (ν : W → S → ℝ)
    (hν1 : ∀ w, ∑ s, ν w s = 1) (j₀ : Fin p) (x : (ℝ × ℝ) × (Fin p → W)) (ha : 0 < x.1.1)
    (hθ : ∀ s : Fin p → S, 0 < 1 + x.1.2 * ∏ j, f (x.2 j) (s j)) (ε : S)
    (hU : 0 < 1 + x.1.2 * (f (x.2 j₀) ε * ∏ j ∈ univ.erase j₀,
      ∑ s, ν (x.2 j) s * f (x.2 j) s)) :
    ∑ σ : Fin p → S, (∏ j, ν (x.2 j) (σ j)) *
        exp (productTheta f x (Function.update σ j₀ ε)) =
      exp (productSite f (fun w => ∑ s, ν w s * f w s) j₀ x ε) := by
  classical
  have hexp : ∀ σ : Fin p → S, exp (productTheta f x (Function.update σ j₀ ε)) =
      x.1.1 * (1 + x.1.2 * ∏ j, (if j = j₀ then f (x.2 j₀) ε else f (x.2 j) (σ j))) :=
    fun σ => by
      have h := Real.exp_log (mul_pos ha (hθ (Function.update σ j₀ ε)))
      rw [productTheta, h]
      congr 3
      exact prod_congr rfl fun j _ => by
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
  simp_rw [hexp, mul_left_comm _ x.1.1, ← mul_sum]
  rw [Finset.sum_prod_weights_mul_one_add_mul_prod (fun j s => ν (x.2 j) s)
    (fun j s => if j = j₀ then f (x.2 j₀) ε else f (x.2 j) s) (fun j => hν1 _) x.1.2]
  rw [productSite, Real.exp_log (mul_pos ha hU)]
  congr 3
  rw [← mul_prod_erase univ _ (mem_univ j₀)]
  congr 1
  · simp [← sum_mul, hν1]
  · exact prod_congr rfl fun j hj => by simp [(mem_erase.1 hj).1]

/-- **`r` independent clauses:** `⟨ℰ_r(·, ε)⟩_X = exp ∑_{j < r} U_j(ε)`. The spins of different
clauses are independent, so the average of the product `ℰ_r = ∏_j exp θ_j` is the product of the
averages. -/
theorem sum_prod_mul_exp_sum_productTheta_update (f : W → S → ℝ) (ν : W → S → ℝ)
    (hν1 : ∀ w, ∑ s, ν w s = 1) (j₀ : Fin p) (r : ℕ) (y : Fin r → (ℝ × ℝ) × (Fin p → W))
    (ha : ∀ j, 0 < (y j).1.1)
    (hθ : ∀ j, ∀ s : Fin p → S, 0 < 1 + (y j).1.2 * ∏ k, f ((y j).2 k) (s k)) (ε : S)
    (hU : ∀ j, 0 < 1 + (y j).1.2 * (f ((y j).2 j₀) ε * ∏ k ∈ univ.erase j₀,
      ∑ s, ν ((y j).2 k) s * f ((y j).2 k) s)) :
    ∑ σ : Fin r → Fin p → S, (∏ j : Fin r, ∏ k : Fin p, ν ((y j).2 k) (σ j k)) *
        exp (∑ j, productTheta f (y j) (Function.update (σ j) j₀ ε)) =
      exp (∑ j, productSite f (fun w => ∑ s, ν w s * f w s) j₀ (y j) ε) := by
  classical
  have h := prod_sum_mul_eq_sum_prod_mul_prod (J := Fin r) (S := Fin p → S)
    (fun j s => ∏ k, ν ((y j).2 k) (s k))
    (fun j s => exp (productTheta f (y j) (Function.update s j₀ ε)))
  simp_rw [← Real.exp_sum] at h
  rw [← h, Real.exp_sum]
  exact prod_congr rfl fun j _ =>
    sum_prod_mul_exp_productTheta_update f ν hν1 j₀ (y j) (ha j) (hθ j) ε (hU j)


section Identification

variable [Nonempty S] [MeasurableSpace W]

/-- **Exercise 6.5.2 (the identification used in the proof of Theorem 6.5.1).** The `U`-form
free energy of one site, `V = E_r E_y log ∑_ε exp ∑_{j<r} U(y_j)(ε)`, is `log |S|` plus the book's
`E log ⟨Av ℰ_r⟩_X`: for `r ~ Po(γ)` clauses with i.i.d. marks `y_j = ((a_j, b_j), w_j)` and
independent spins of laws `ν (w_{j,k})`, `⟨Av ℰ_r⟩_X = |S|⁻¹ ∑_ε ∑_σ (∏_{j,k} ν(w_{j,k})(σ_{j,k}))
exp ∑_j θ_j(σ_j, ε)`, where the `j₀`-th spin is the free spin `ε` of (6.49) (its own average is
irrelevant, the weights sum to `1`). -/
theorem siteFreeEnergy_productSite_eq (Qab : Measure (ℝ × ℝ)) [IsProbabilityMeasure Qab]
    (Q : Measure W) [IsProbabilityMeasure Q] (f : W → S → ℝ) (ν : W → S → ℝ)
    (hν1 : ∀ w, ∑ s, ν w s = 1) (j₀ : Fin p) (F : W → ℝ)
    (hA : ProductAssumptions (Qab.map Prod.snd) Q f (fun w => ∑ s, ν w s * f w s) j₀ F)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab)
    (γ : ℝ≥0) :
    siteFreeEnergy (Qab.prod (Measure.pi fun _ : Fin p => Q))
        (productSite f (fun w => ∑ s, ν w s * f w s) j₀) γ =
      log (Fintype.card S) + ∫ r, ∫ y, log ((Fintype.card S : ℝ)⁻¹ * ∑ ε : S,
          ∑ σ : Fin r → Fin p → S, (∏ j : Fin r, ∏ k : Fin p, ν ((y j).2 k) (σ j k)) *
            exp (∑ j : Fin r, productTheta f (y j) (Function.update (σ j) j₀ ε)))
        ∂Measure.infinitePi (fun _ : ℕ => Qab.prod (Measure.pi fun _ : Fin p => Q))
        ∂poissonMeasure γ := by
  set m : W → ℝ := fun w => ∑ s, ν w s * f w s with hm
  set μ := Qab.prod (Measure.pi fun _ : Fin p => Q) with hμ
  have hbw := measurePreserving_map_snd_prod Qab (Measure.pi fun _ : Fin p => Q)
  have hgood : ∀ᵐ x ∂μ, 0 < x.1.1 ∧ (∀ s : Fin p → S, 0 < 1 + x.1.2 * ∏ j, f (x.2 j) (s j)) ∧
      ∀ ε : S, 0 < 1 + x.1.2 * (f (x.2 j₀) ε * ∏ j ∈ univ.erase j₀, m (x.2 j)) := by
    have h1 : ∀ᵐ x ∂μ, 0 < x.1.1 := Measure.quasiMeasurePreserving_fst.ae ha
    have h2 := hbw.quasiMeasurePreserving.ae hA.pos_theta
    have h3 := hbw.quasiMeasurePreserving.ae hA.pos_site
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3⟩
  have hum := measurable_productSite f m j₀ hA.measurable_f hA.measurable_m
  have hBi := integrable_productBound Qab Q f m j₀ F hA ha hla
  have hu : Integrable (fun x => ∑ s, |productSite f m j₀ x s|) μ := by
    refine Integrable.mono' hBi (Finset.measurable_sum _ fun s _ =>
      continuous_abs.measurable.comp (hum s)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)
  have hN : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
  have hpt : ∀ r : ℕ, ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ => μ),
      log ((Fintype.card S : ℝ)⁻¹ * ∑ ε : S, ∑ σ : Fin r → Fin p → S,
          (∏ j : Fin r, ∏ k : Fin p, ν ((y j).2 k) (σ j k)) *
            exp (∑ j : Fin r, productTheta f (y j) (Function.update (σ j) j₀ ε))) =
        log (∑ s, exp (∑ j ∈ range r, productSite f m j₀ (y j) s)) -
          log (Fintype.card S) := fun r => by
    have hy : ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ j : ℕ, 0 < (y j).1.1 ∧
        (∀ s : Fin p → S, 0 < 1 + (y j).1.2 * ∏ k, f ((y j).2 k) (s k)) ∧
        ∀ ε : S, 0 < 1 + (y j).1.2 * (f ((y j).2 j₀) ε * ∏ k ∈ univ.erase j₀, m ((y j).2 k)) :=
      ae_all_iff.2 fun j =>
        (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).quasiMeasurePreserving.ae hgood
    filter_upwards [hy] with y hy
    have hblock : ∀ ε : S, ∑ σ : Fin r → Fin p → S,
        (∏ j : Fin r, ∏ k : Fin p, ν ((y j).2 k) (σ j k)) *
        exp (∑ j : Fin r, productTheta f (y j) (Function.update (σ j) j₀ ε)) =
        exp (∑ j ∈ range r, productSite f m j₀ (y j) ε) := fun ε => by
      rw [← Fin.sum_univ_eq_sum_range (fun j => productSite f m j₀ (y j) ε) r]
      exact sum_prod_mul_exp_sum_productTheta_update f ν hν1 j₀ r (fun j => y j)
        (fun j => (hy j).1) (fun j => (hy j).2.1) ε (fun j => (hy j).2.2 ε)
    simp_rw [hblock]
    rw [Real.log_mul (inv_ne_zero hN.ne') (sum_pos (fun s _ => exp_pos _)
      univ_nonempty).ne', Real.log_inv]
    ring
  have hinner : ∀ r : ℕ, ∫ y, log ((Fintype.card S : ℝ)⁻¹ * ∑ ε : S,
          ∑ σ : Fin r → Fin p → S, (∏ j : Fin r, ∏ k : Fin p, ν ((y j).2 k) (σ j k)) *
            exp (∑ j : Fin r, productTheta f (y j) (Function.update (σ j) j₀ ε)))
        ∂Measure.infinitePi (fun _ : ℕ => μ) =
      (∫ y, log (∑ s, exp (∑ j ∈ range r, productSite f m j₀ (y j) s))
        ∂Measure.infinitePi (fun _ : ℕ => μ)) - log (Fintype.card S) := fun r => by
    rw [integral_congr_ae (hpt r),
      integral_sub (integrable_log_sum_exp_range μ _ hum hu r) (integrable_const _)]
    simp
  simp_rw [hinner]
  rw [integral_sub (integrable_integral_log_sum_exp_range μ _ hum hu γ) (integrable_const _)]
  simp [siteFreeEnergy]

omit [Nonempty S] in
/-- **`E log ⟨exp θ⟩_X = E log a + E log (1 + b ∏_j m_j)`**: the middle term of (6.105), for the
mark `x = ((a, b), w)` of any joint law of `(a, b)` independent of `w`. -/
theorem integral_log_sum_prod_mul_exp_productTheta (Qab : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Qab] (Q : Measure W) [IsProbabilityMeasure Q] (f : W → S → ℝ)
    (ν : W → S → ℝ) (hν1 : ∀ w, ∑ s, ν w s = 1) (j₀ : Fin p) (F : W → ℝ)
    (hA : ProductAssumptions (Qab.map Prod.snd) Q f (fun w => ∑ s, ν w s * f w s) j₀ F)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab) :
    ∫ x, log (∑ σ : Fin p → S, (∏ j, ν (x.2 j) (σ j)) * exp (productTheta f x σ))
        ∂Qab.prod (Measure.pi fun _ : Fin p => Q) =
      ∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × (Fin p → W), log (1 + z.1 * ∏ j, ∑ s, ν (z.2 j) s *
        f (z.2 j) s) ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q) := by
  set μ := Qab.prod (Measure.pi fun _ : Fin p => Q) with hμ
  have hbw := measurePreserving_map_snd_prod Qab (Measure.pi fun _ : Fin p => Q)
  have h1 : ∀ᵐ x ∂μ, 0 < x.1.1 := Measure.quasiMeasurePreserving_fst.ae ha
  have h2 := hbw.quasiMeasurePreserving.ae hA.pos_theta
  have h3 := hbw.quasiMeasurePreserving.ae hA.pos_mean
  have hpt : ∀ᵐ x ∂μ, log (∑ σ : Fin p → S, (∏ j, ν (x.2 j) (σ j)) * exp (productTheta f x σ)) =
      log x.1.1 + log (1 + x.1.2 * ∏ j, ∑ s, ν (x.2 j) s * f (x.2 j) s) := by
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [sum_prod_mul_exp_productTheta f ν hν1 x hx1 hx2]
    exact Real.log_mul hx1.ne' hx3.ne'
  have hf1 : Integrable (fun x : (ℝ × ℝ) × (Fin p → W) => log x.1.1) μ :=
    (measurePreserving_fst (μ := Qab) (ν := Measure.pi fun _ : Fin p => Q)
      ).integrable_comp_of_integrable hla
  have hf2 : Integrable (fun x : (ℝ × ℝ) × (Fin p → W) =>
      log (1 + x.1.2 * ∏ j, ∑ s, ν (x.2 j) s * f (x.2 j) s)) μ :=
    hbw.integrable_comp_of_integrable hA.integrable_mean
  rw [integral_congr_ae hpt, integral_add hf1 hf2]
  congr 1
  · have h := integral_map (measurePreserving_fst (μ := Qab)
      (ν := Measure.pi fun _ : Fin p => Q)).aemeasurable
      (f := fun ab : ℝ × ℝ => log ab.1)
      (Real.measurable_log.comp measurable_fst).aestronglyMeasurable
    rw [(measurePreserving_fst (μ := Qab) (ν := Measure.pi fun _ : Fin p => Q)).map_eq] at h
    exact h.symm
  · have h := integral_map hbw.aemeasurable (hbw.map_eq ▸ hA.integrable_mean.aestronglyMeasurable)
    rw [hbw.map_eq] at h
    exact h.symm

end Identification

section CavityPressure

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Nonempty S] [MeasurableSpace S]
  [MeasurableSingletonClass S] [MeasurableSpace W]

/-- **Franz-Leone bound in cavity-pressure form (Talagrand Theorem 6.5.1), for the repository's
diluted model.** For the clause term (6.117)
`exp θ(σ) = a (1 + b ∏_j f_{w_j}(σ_j))`, spins averaged against independent laws `ν (w_j)` (the
book's `⟨·⟩_X`, for spins of mean `X_j`, e.g. `ν w s = (1 + s X_j) / 2` on `S = {-1, 1}`), and any
joint law of `(a, b)` independent of `w`,
`N⁻¹ E log ∑_σ exp (dilutedEnergy ..) ≤ p(γ, μ) + K γ / N`, `K = 2 (p - 1) ∫ B`, where
`p(γ, μ) = log |S| - (γ (p - 1) / p) E log ⟨exp θ⟩_X + E log ⟨Av ℰ_r⟩_X` is (6.105) with
`r ~ Po(γ)` and `⟨Av ℰ_r⟩_X = |S|⁻¹ ∑_ε ∑_σ (∏ ν) exp ∑_{j<r} θ_j(σ_j, ε)`. -/
theorem franzLeone_free_energy_le_cavityPressure (hp : 0 < p) (Qab : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Qab] (Q : Measure W) [IsProbabilityMeasure Q] (f : W → S → ℝ)
    (ν : W → S → ℝ) (hν1 : ∀ w, ∑ s, ν w s = 1) (j₀ : Fin p) (F : W → ℝ)
    (hA : ProductAssumptions (Qab.map Prod.snd) Q f (fun w => ∑ s, ν w s * f w s) j₀ F)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab)
    {γ l : ℝ} (hγ : 0 ≤ γ) (hl : l * ((Fintype.card ι - 1).choose (p - 1) : ℝ) = γ) :
    (Fintype.card ι : ℝ)⁻¹ * ∫ ω, log (∑ σ, exp (dilutedEnergy p (productTheta f)
          (fun I => (ω I).1) (fun I => (ω I).2) σ))
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure l.toNNReal).prod (Measure.infinitePi fun _ : ℕ =>
            Qab.prod (Measure.pi fun _ : Fin p => Q))) ≤
      (log (Fintype.card S) -
          γ / p * (p - 1) * ∫ x, log (∑ σ : Fin p → S, (∏ j, ν (x.2 j) (σ j)) *
            exp (productTheta f x σ)) ∂Qab.prod (Measure.pi fun _ : Fin p => Q) +
        ∫ r, ∫ y, log ((Fintype.card S : ℝ)⁻¹ * ∑ ε : S,
            ∑ σ : Fin r → Fin p → S, (∏ j : Fin r, ∏ k : Fin p, ν ((y j).2 k) (σ j k)) *
              exp (∑ j : Fin r, productTheta f (y j) (Function.update (σ j) j₀ ε)))
          ∂Measure.infinitePi (fun _ : ℕ => Qab.prod (Measure.pi fun _ : Fin p => Q))
          ∂poissonMeasure γ.toNNReal) +
        2 * γ * (∫ x, productBound f (fun w => ∑ s, ν w s * f w s) j₀ x
          ∂Qab.prod (Measure.pi fun _ : Fin p => Q)) * (p - 1) / Fintype.card ι := by
  have h := franzLeone_diluted_free_energy_le (ι := ι) hp Qab Q f (fun w => ∑ s, ν w s * f w s)
    j₀ F hA ha hla hγ hl
  rw [siteFreeEnergy_productSite_eq Qab Q f ν hν1 j₀ F hA ha hla γ.toNNReal,
    ← integral_log_sum_prod_mul_exp_productTheta Qab Q f ν hν1 j₀ F hA ha hla] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **Franz-Leone bound in cavity-pressure form, from the book's data (Talagrand Theorem 6.5.1).**
The same bound with the hypotheses of the
book on `f`, `b` and the weights `ν`, and `m_j = ⟨f_j⟩_X`: no assumption on `m` is made (see
`ProductAssumptions.of_averages`). The assumptions beyond (6.117)-(6.120) are the moments of `f`
and the integrability of `log (1 + b ∏_j f_j(s_j))`; (6.119) is `|b| ∏ F ≤ 1`. -/
theorem franzLeone_free_energy_le_cavityPressure_of_averages (hp : 0 < p) (Qab : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Qab] (Q : Measure W) [IsProbabilityMeasure Q] (f : W → S → ℝ)
    (ν : W → S → ℝ) (j₀ : Fin p) (F : W → ℝ)
    (hf : ∀ (k : ℕ) (s : Fin k → S), Integrable (fun w => ∏ l, f w (s l)) Q)
    (hsign : (∀ w s, 0 ≤ f w s) ∨ Even p)
    (hfm : ∀ s, Measurable fun w => f w s) (hνm : ∀ s, Measurable fun w => ν w s)
    (hν0 : ∀ w s, 0 ≤ ν w s) (hν1 : ∀ w, ∑ s, ν w s = 1)
    (hb : ∀ n : ℕ, 0 ≤ ∫ b, (-b) ^ (n + 1) ∂Qab.map Prod.snd) (hF : ∀ w s, |f w s| ≤ F w)
    (hρ : ∀ᵐ z ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q),
      |z.1| * ∏ j, F (z.2 j) ≤ 1)
    (hpθ : ∀ᵐ z ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q),
      ∀ s : Fin p → S, 0 < 1 + z.1 * ∏ j, f (z.2 j) (s j))
    (hiθ : ∀ s : Fin p → S, Integrable
      (fun z : ℝ × (Fin p → W) => log (1 + z.1 * ∏ j, f (z.2 j) (s j)))
      ((Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q)))
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab)
    {γ l : ℝ} (hγ : 0 ≤ γ) (hl : l * ((Fintype.card ι - 1).choose (p - 1) : ℝ) = γ) :
    (Fintype.card ι : ℝ)⁻¹ * ∫ ω, log (∑ σ, exp (dilutedEnergy p (productTheta f)
          (fun I => (ω I).1) (fun I => (ω I).2) σ))
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure l.toNNReal).prod (Measure.infinitePi fun _ : ℕ =>
            Qab.prod (Measure.pi fun _ : Fin p => Q))) ≤
      (log (Fintype.card S) -
          γ / p * (p - 1) * ∫ x, log (∑ σ : Fin p → S, (∏ j, ν (x.2 j) (σ j)) *
            exp (productTheta f x σ)) ∂Qab.prod (Measure.pi fun _ : Fin p => Q) +
        ∫ r, ∫ y, log ((Fintype.card S : ℝ)⁻¹ * ∑ ε : S,
            ∑ σ : Fin r → Fin p → S, (∏ j : Fin r, ∏ k : Fin p, ν ((y j).2 k) (σ j k)) *
              exp (∑ j : Fin r, productTheta f (y j) (Function.update (σ j) j₀ ε)))
          ∂Measure.infinitePi (fun _ : ℕ => Qab.prod (Measure.pi fun _ : Fin p => Q))
          ∂poissonMeasure γ.toNNReal) +
        2 * γ * (∫ x, productBound f (fun w => ∑ s, ν w s * f w s) j₀ x
          ∂Qab.prod (Measure.pi fun _ : Fin p => Q)) * (p - 1) / Fintype.card ι :=
  franzLeone_free_energy_le_cavityPressure hp Qab Q f ν hν1 j₀ F
    (ProductAssumptions.of_averages _ Q f ν j₀ F hf hsign hfm hνm hν0 hν1 hb hF hρ hpθ hiθ)
    ha hla hγ hl

end CavityPressure

end SpinGlasses
