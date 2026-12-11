/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityGibbsAverage

/-!
# The cavity law `⟨Av ·⟩`: the Gibbs measure of the smaller system times free spins

Removing a set `A` of sites, Talagrand's cavity averages `⟨Av F⟩` (Section 6.4, (6.72), and the
proof of Lemma 6.7.10) are integrals of `F` against the law `Q` of a configuration whose spins
outside `A` follow the Gibbs measure of the smaller system and whose spins on `A` are independent
with law `η`. This file names `Q` and proves that `⟨f⟩ = ∫ f ℰ dQ / ∫ ℰ dQ` for the Gibbs average of
the whole system, for non positive terms `θ` which need not be bounded (the proof of
`integral_tilted_dilutedEnergy_eq_cavity_div` only uses boundedness through `exp (energy) ≤ C`).

## Main declarations

* `SpinGlasses.cavityLaw`: the law `Q`.
* `SpinGlasses.integral_cavityLaw`: `∫ F dQ` as the iterated integral of (6.72).
* `SpinGlasses.integral_tilted_dilutedEnergy_eq_integral_cavityLaw_div`: the cavity formula
  `⟨f⟩' = ⟨Av f ℰ⟩ / ⟨Av ℰ⟩` of (6.207)–(6.208) for non positive `θ`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.72), (6.206)--(6.208).
-/

@[expose] public section

open Finset MeasureTheory Real

namespace SpinGlasses

variable {ι X T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace X]

/-- **The cavity law `Q`.** The Gibbs measure of the system on the sites outside `A` (with the
counts `r₀` and parameters `t₀` of the clauses avoiding `A`) times the product of `η` over the
sites of `A`, transported to the configurations of all sites. Talagrand's `⟨Av F⟩` is `∫ F dQ`. -/
noncomputable def cavityLaw (p : ℕ) (θ : T → (Fin p → X) → ℝ) (η : Measure X) (A : Finset ι)
    (r₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ)
    (t₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ → T) : Measure (ι → X) :=
  (((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ r₀ t₀)).prod
    (Measure.pi fun _ : {j // ¬ j ∉ A} => η)).map
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm

variable [MeasurableSpace T] {p : ℕ} {θ : T → (Fin p → X) → ℝ}

/-- Non positive terms give a non positive energy. -/
theorem dilutedEnergy_nonpos (hθ0 : ∀ t x, θ t x ≤ 0) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (σ : ι → X) : dilutedEnergy p θ r t σ ≤ 0 :=
  Finset.sum_nonpos fun _ _ => Finset.sum_nonpos fun _ _ => hθ0 _ _

/-- The smaller system's Gibbs measure is a probability measure for non positive terms. -/
theorem isProbabilityMeasure_tilted_dilutedEnergy (hθm : ∀ t, Measurable (θ t))
    (hθ0 : ∀ t x, θ t x ≤ 0) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T) :
    IsProbabilityMeasure ((Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t)) :=
  isProbabilityMeasure_tilted_of_ae_le (measurable_dilutedEnergy p hθm r t).aemeasurable
    (C := 0) (ae_of_all _ (dilutedEnergy_nonpos hθ0 r t))

/-- The cavity law is a probability measure. -/
theorem isProbabilityMeasure_cavityLaw (hθm : ∀ t, Measurable (θ t)) (hθ0 : ∀ t x, θ t x ≤ 0)
    (η : Measure X) [IsProbabilityMeasure η] (A : Finset ι)
    (r₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ)
    (t₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ → T) :
    IsProbabilityMeasure (cavityLaw p θ η A r₀ t₀) := by
  have := isProbabilityMeasure_tilted_dilutedEnergy hθm hθ0 η (ι := {j // j ∉ A}) r₀ t₀
  unfold cavityLaw
  infer_instance

/-- **`∫ F dQ` as the iterated integral of (6.72).** The inner integral is over the free spins of
`A`, the outer one against the Gibbs measure of the smaller system. -/
theorem integral_cavityLaw (η : Measure X) [IsProbabilityMeasure η] (A : Finset ι)
    (r₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ)
    (t₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ → T) {F : (ι → X) → ℝ}
    (hF : Integrable F (cavityLaw p θ η A r₀ t₀)) :
    ∫ σ, F σ ∂cavityLaw p θ η A r₀ t₀ =
      ∫ ρ, ∫ τ, F ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, τ))
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
        ∂(Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ r₀ t₀) := by
  rw [cavityLaw] at hF ⊢
  rw [integral_map_equiv]
  exact integral_prod _ ((integrable_map_equiv _ _).1 hF)

/-- **The unnormalized Gibbs integral through the cavity law.** For bounded measurable `g`,
`∫ g e^{E} dη^ι = Z_- ∫ g ℰ dQ`, where `Z_-` is the partition function of the smaller system and
`ℰ = exp (cavity energy)`. -/
theorem integral_mul_exp_dilutedEnergy_eq_mul_integral_cavityLaw
    (hθm : ∀ t, Measurable (θ t)) (hθ0 : ∀ t x, θ t x ≤ 0)
    (η : Measure X) [IsProbabilityMeasure η] (A : Finset ι)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {g : (ι → X) → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ σ, |g σ| ≤ C) :
    ∫ σ, g σ * exp (dilutedEnergy p θ r t σ) ∂(Measure.pi fun _ : ι => η) =
      (∫ ρ, exp (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A) ρ)
          ∂(Measure.pi fun _ : {j // j ∉ A} => η)) *
        ∫ σ, g σ * exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t σ)
          ∂cavityLaw p θ η A (r ∘ restrictClause A) (t ∘ restrictClause A) := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A) with he
  have hbd : ∀ (r' : {I : Finset ι // I.card = p} → ℕ) σ,
      |g σ * exp (dilutedEnergy p θ r' t σ)| ≤ C := fun r' σ => by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    calc |g σ| * exp (dilutedEnergy p θ r' t σ) ≤ C * 1 :=
          mul_le_mul (hC σ) (exp_le_one_iff.2 (dilutedEnergy_nonpos hθ0 r' t σ)) (exp_pos _).le
            ((abs_nonneg _).trans (hC σ))
      _ = C := mul_one C
  have hint : Integrable (fun σ => g σ * exp (dilutedEnergy p θ r t σ))
      (Measure.pi fun _ : ι => η) :=
    Integrable.of_bound
      (hg.mul (measurable_exp.comp (measurable_dilutedEnergy p hθm r t))).aestronglyMeasurable C
      (ae_of_all _ fun σ => by simpa using hbd r σ)
  haveI := isProbabilityMeasure_cavityLaw hθm hθ0 η A (r ∘ restrictClause A)
    (t ∘ restrictClause A)
  have hQ : Integrable (fun σ => g σ * exp (dilutedEnergy p θ
      (fun I => if Disjoint I.1 A then 0 else r I) t σ))
      (cavityLaw p θ η A (r ∘ restrictClause A) (t ∘ restrictClause A)) :=
    Integrable.of_bound
      (hg.mul (measurable_exp.comp (measurable_dilutedEnergy p hθm _ t))).aestronglyMeasurable C
      (ae_of_all _ fun σ => by simpa using hbd _ σ)
  rw [integral_pi_eq_integral_integral_piEquivPiSubtypeProd_symm _ (· ∉ A) hint,
    integral_cavityLaw η A _ _ hQ, integral_tilted_eq_div]
  have hZ : 0 < ∫ ρ, exp (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A) ρ)
      ∂(Measure.pi fun _ : {j // j ∉ A} => η) :=
    integral_exp_pos_of_ae_le (measurable_dilutedEnergy p hθm _ _).aemeasurable (C := 0)
      (ae_of_all _ (dilutedEnergy_nonpos hθ0 _ _))
  rw [mul_div_cancel₀ _ hZ.ne']
  refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only
  have h : dilutedEnergy p θ r t (e.symm (ρ, τ)) =
      dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A) ρ +
        dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t (e.symm (ρ, τ)) := by
    rw [dilutedEnergy_eq_restrict_add p θ r t _ A]
    congr 2
    funext j
    exact piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => X) _ ρ τ j
  rw [h, exp_add]
  ring

/-- **The cavity formula (6.72), (6.207)--(6.208).** For non positive terms (not necessarily
bounded) and a bounded measurable `f`, the Gibbs average of the whole system is
`⟨f⟩' = ⟨Av f ℰ⟩ / ⟨Av ℰ⟩`, the averages on the right being integrals against the cavity law. -/
theorem integral_tilted_dilutedEnergy_eq_integral_cavityLaw_div
    (hθm : ∀ t, Measurable (θ t)) (hθ0 : ∀ t x, θ t x ≤ 0)
    (η : Measure X) [IsProbabilityMeasure η] (A : Finset ι)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {f : (ι → X) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) :
    ∫ σ, f σ ∂(Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t) =
      (∫ σ, f σ * exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t σ)
          ∂cavityLaw p θ η A (r ∘ restrictClause A) (t ∘ restrictClause A)) /
        ∫ σ, exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t σ)
          ∂cavityLaw p θ η A (r ∘ restrictClause A) (t ∘ restrictClause A) := by
  have hZ : 0 < ∫ ρ, exp (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A) ρ)
      ∂(Measure.pi fun _ : {j // j ∉ A} => η) :=
    integral_exp_pos_of_ae_le (measurable_dilutedEnergy p hθm _ _).aemeasurable (C := 0)
      (ae_of_all _ (dilutedEnergy_nonpos hθ0 _ _))
  have h1 := integral_mul_exp_dilutedEnergy_eq_mul_integral_cavityLaw hθm hθ0 η A r t hf hC
  have h2 := integral_mul_exp_dilutedEnergy_eq_mul_integral_cavityLaw hθm hθ0 η A r t
    (g := fun _ => 1) measurable_const (C := 1) (fun _ => by simp)
  simp only [one_mul] at h2
  rw [integral_tilted_eq_div, h1, h2, mul_div_mul_left _ _ hZ.ne']

section Marginals

variable (η : Measure X) [IsProbabilityMeasure η] (A : Finset ι)
  (r₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ)
  (t₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ → T)

/-- Under the cavity law, the spin at a site outside `A` has the law of the corresponding spin of
the Gibbs measure of the smaller system. -/
theorem map_apply_cavityLaw_of_notMem [IsProbabilityMeasure
      ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ r₀ t₀))]
    {i : ι} (h : i ∉ A) :
    (cavityLaw p θ η A r₀ t₀).map (fun σ => σ i) =
      ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ r₀ t₀)).map
        (fun ρ => ρ ⟨i, h⟩) := by
  rw [cavityLaw, Measure.map_map (measurable_pi_apply i) (MeasurableEquiv.measurable _)]
  have hfun : (fun σ : ι → X => σ i) ∘ (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : ι => X) (· ∉ A)).symm = (fun ρ : ({j // j ∉ A} → X) => ρ ⟨i, h⟩) ∘ Prod.fst := by
    funext z
    simp [MeasurableEquiv.piEquivPiSubtypeProd, h]
  rw [hfun, ← Measure.map_map (measurable_pi_apply _) measurable_fst, Measure.map_fst_prod]
  simp

/-- Under the cavity law, the spin at a site of `A` has the law `η`. -/
theorem map_apply_cavityLaw_of_mem [IsProbabilityMeasure
      ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ r₀ t₀))]
    {i : ι} (h : i ∈ A) :
    (cavityLaw p θ η A r₀ t₀).map (fun σ => σ i) = η := by
  rw [cavityLaw, Measure.map_map (measurable_pi_apply i) (MeasurableEquiv.measurable _)]
  have hfun : (fun σ : ι → X => σ i) ∘ (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : ι => X) (· ∉ A)).symm =
      (fun τ : ({j // ¬ j ∉ A} → X) => τ ⟨i, not_not.2 h⟩) ∘ Prod.snd := by
    funext z
    simp [MeasurableEquiv.piEquivPiSubtypeProd, h]
  rw [hfun, ← Measure.map_map (measurable_pi_apply _) measurable_snd, Measure.map_snd_prod]
  simp only [measure_univ, one_smul]
  exact (measurePreserving_eval (fun _ : {j // ¬ j ∉ A} => η) _).map_eq

end Marginals

end SpinGlasses
