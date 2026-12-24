/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FranzLeoneProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FranzLeoneDecoupledSites
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
public import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable

/-!
# The Franz-Leone bound (Talagrand, Theorem 6.5.1)

Under the product structure (6.117) of the clause term and the conditions (6.118)-(6.120) (in the
envelope form needed to expand the logarithm), the free energy per site of the diluted model with
clause counts `Po(l)`, `l C(N-1, p-1) = γ`, is at most
`V - (γ (p - 1) / p) E log ⟨exp θ⟩_X + 2 γ (∫ B) (p - 1) / N`,
where `V = siteFreeEnergy` is the free energy of one site with field counts `Po(γ)`
(`log 2 + E log ⟨Av ℰ_r⟩_X` in the book) and `B = ∑|θ| + ∑|U|`.

The interpolation behind this bound is a Poisson cloud with independent counts and marks.
At `t = 1` the site counts vanish almost surely and the clause counts and marks are i.i.d. pairs
`(n_I, (τ_{I,j})_j)` of law `Po(l) ⊗ ν^{⊗ℕ}`, which is the disorder law of `Model.lean` and
`Disorder.lean`: the second part of the file identifies the two presentations and states
Theorem 6.5.1 for `dilutedEnergy`.

## Main declarations

* `SpinGlasses.franzLeone_free_energy_le`
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace SpinGlasses

section PoissonCloud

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
    {γ l : ℝ} (hγ : 0 ≤ γ) (hl : l * ((Fintype.card ι - 1).choose (p - 1) : ℝ) = γ) :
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

end PoissonCloud

section DilutedModel

variable {C ι S T : Type*} [Fintype C] [Fintype ι] [MeasurableSpace T]

/-- **The disorder law of the diluted model from the cloud.** The clause counts and the marks of the
clause terms, regrouped as the pairs `(n_I, (τ_{I,j})_j)`, have the law `⊗_I (Po(l) ⊗ ν^{⊗ℕ})` of
the per-clause disorder of Section 6.2, when the clause means are `l`. -/
theorem map_cloud_clauses_eq (ν : Measure T) [IsProbabilityMeasure ν] (mean : C ⊕ ι → ℝ≥0)
    (l : ℝ≥0) (hmean : ∀ I : C, mean (Sum.inl I) = l) :
    ((Measure.pi fun a : C ⊕ ι => poissonMeasure (mean a)).prod
        (Measure.infinitePi fun _ : (C ⊕ ι) × ℕ => ν)).map
      (fun z (I : C) => (z.1 (Sum.inl I), fun j : ℕ => z.2 (Sum.inl I, j))) =
      Measure.pi fun _ : C => (poissonMeasure l).prod (Measure.infinitePi fun _ : ℕ => ν) := by
  have hinj : Function.Injective fun p : C × ℕ => ((Sum.inl p.1 : C ⊕ ι), p.2) := fun a b h => by
    have := Prod.mk.inj h
    exact Prod.ext (Sum.inl_injective this.1) this.2
  have ha : (Measure.pi fun a : C ⊕ ι => poissonMeasure (mean a)).map
      (fun n (I : C) => n (Sum.inl I)) = Measure.pi fun _ : C => poissonMeasure l := by
    have h := (measurePreserving_sumPiEquivProdPi (X := fun _ : C ⊕ ι => ℕ)
      (fun a : C ⊕ ι => poissonMeasure (mean a))).map_eq
    have hfst : (fun (n : C ⊕ ι → ℕ) (I : C) => n (Sum.inl I)) =
        Prod.fst ∘ (MeasurableEquiv.sumPiEquivProdPi (fun _ : C ⊕ ι => ℕ)) := rfl
    rw [hfst, ← Measure.map_map measurable_fst (MeasurableEquiv.measurable _)]
    rw [show (MeasurableEquiv.sumPiEquivProdPi (fun _ : C ⊕ ι => ℕ) : (C ⊕ ι → ℕ) → _) = _ from rfl,
      h, Measure.map_fst_prod]
    simp [hmean]
  have hb := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => ν) hinj
  have hfun : (fun (z : (C ⊕ ι → ℕ) × ((C ⊕ ι) × ℕ → T)) (I : C) =>
      (z.1 (Sum.inl I), fun j : ℕ => z.2 (Sum.inl I, j))) =
      (fun (w : (C → ℕ) × (C × ℕ → T)) (I : C) => (w.1 I, fun j : ℕ => w.2 (I, j))) ∘
        Prod.map (fun (n : C ⊕ ι → ℕ) (I : C) => n (Sum.inl I))
          (fun (τ : (C ⊕ ι) × ℕ → T) (q : C × ℕ) => τ (Sum.inl q.1, q.2)) := rfl
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop)
    (by fun_prop), ha, hb]
  exact Measure.map_pi_prod_infinitePi_curry (poissonMeasure l) ν


section Energy

variable [LinearOrder ι] {p : ℕ}

omit [MeasurableSpace T] in
/-- With no site term, the cloud energy is the energy `dilutedEnergy` of the per-clause model. -/
theorem cloudEnergy_eq_dilutedEnergy (θ : T → (Fin p → S) → ℝ) (u : T → S → ℝ)
    (n : {I : Finset ι // I.card = p} ⊕ ι → ℕ) (hn : ∀ i, n (Sum.inr i) = 0)
    (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → T) (σ : ι → S) :
    cloudEnergy (fun b j (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → T) =>
        dilutedCloudTerm θ u b (τ (b, j))) n τ σ =
      dilutedEnergy p θ (fun I => n (Sum.inl I)) (fun I j => τ (Sum.inl I, j)) σ := by
  simp only [cloudEnergy, Fintype.sum_sum_type, hn, range_zero, sum_empty, sum_const_zero,
    add_zero, dilutedEnergy, dilutedCloudTerm, Sum.elim_inl]

end Energy


omit [MeasurableSpace T] in
/-- The energy of the diluted model is measurable in the disorder `ω = (n_I, (t_{I,j})_j)_I` when
`θ` is measurable in the parameter. -/
theorem measurable_dilutedEnergy_disorder [MeasurableSpace T] [LinearOrder ι] {p : ℕ} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (θ : T → (Fin p → S) → ℝ)
    (hθm : ∀ s, Measurable fun x => θ x s) (σ : ι → S) :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ := by
  have hθu : Measurable (Function.uncurry θ) := measurable_from_prod_countable_left hθm
  exact measurable_dilutedEnergy_comp p hθu measurable_id measurable_const

section Identification

variable [LinearOrder ι] [Nonempty ι] [Fintype S] [Nonempty S] [MeasurableSpace S]
  [MeasurableSingletonClass S] {p : ℕ}

omit [Nonempty ι] in
/-- **`φ(1)` is the free energy of the diluted model.** At `t = 1` of the interpolation the cloud
free energy `E log Z` equals `E log ∑_σ exp (dilutedEnergy ...)` for the per-clause disorder
`⊗_I (Po(l) ⊗ ν^{⊗ℕ})` of `Disorder.lean`. -/
theorem integral_log_sum_exp_cloudEnergy_one_eq (θ : T → (Fin p → S) → ℝ) (u : T → S → ℝ)
    (ν : Measure T) [IsProbabilityMeasure ν] (B : T → ℝ) (hB : Integrable B ν)
    (hθB : ∀ x s, |θ x s| ≤ B x) (huB : ∀ x s, |u x s| ≤ B x)
    (hθm : ∀ s, Measurable fun x => θ x s) (hum : ∀ s, Measurable fun x => u x s) (γ l : ℝ) :
    ∫ n, ∫ τ, log (∑ σ, exp (cloudEnergy
          (fun b j (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → T) =>
            dilutedCloudTerm θ u b (τ (b, j))) n τ σ))
          ∂Measure.infinitePi (fun _ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ => ν)
        ∂Measure.pi (fun a : {I : Finset ι // I.card = p} ⊕ ι => poissonMeasure
          (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a +
            1 * Sum.elim (fun _ => l) (fun _ => -γ) a).toNNReal) =
      ∫ ω, log (∑ σ, exp (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ))
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure l.toNNReal).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  set mean : {I : Finset ι // I.card = p} ⊕ ι → ℝ≥0 := fun a => (Sum.elim (fun _ => (0 : ℝ))
    (fun _ => γ) a + 1 * Sum.elim (fun _ => l) (fun _ => -γ) a).toNNReal with hmean
  set pn := Measure.pi (fun a => poissonMeasure (mean a)) with hpn
  set P := Measure.infinitePi (fun _ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ => ν) with hP
  obtain ⟨hg, hint, hM⟩ := measurable_and_integrable_dilutedCloudTerm (ι := ι) θ u ν B hB hθB huB
      hθm hum
  obtain ⟨hmeas, hint', hM'⟩ := measurable_and_integrable_marks_cloud_terms (fun _ => ν)
      (dilutedCloudTerm θ u) hg hint hM
  have hF := integrable_log_sum_exp_cloudEnergy_prod
    (ε := fun b j (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → T) =>
      dilutedCloudTerm θ u b (τ (b, j))) hmeas P hint' hM' mean
  set Gf : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    log (∑ σ, exp (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ)) with hGf
  set Ψ : (({I : Finset ι // I.card = p} ⊕ ι → ℕ) × (({I : Finset ι // I.card = p} ⊕ ι) × ℕ → T)) →
      ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) := fun z I =>
    (z.1 (Sum.inl I), fun j : ℕ => z.2 (Sum.inl I, j)) with hΨ
  have hΨm : Measurable Ψ := by fun_prop
  have hGm : Measurable Gf :=
    Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp
      (measurable_dilutedEnergy_disorder θ hθm σ))
  have hn0 : ∀ᵐ n ∂pn, ∀ i : ι, n (Sum.inr i) = 0 :=
    ae_all_iff.2 fun i => HasLaw.ae_eq_zero_of_poisson_zero
      ⟨(measurable_pi_apply _).aemeasurable, by
        rw [(measurePreserving_eval (fun a => poissonMeasure (mean a)) (Sum.inr i)).map_eq]
        simp [hmean]⟩
  have hae : ∀ᵐ z ∂pn.prod P, log (∑ σ, exp (cloudEnergy
      (fun b j (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → T) =>
        dilutedCloudTerm θ u b (τ (b, j))) z.1 z.2 σ)) = Gf (Ψ z) :=
    (Measure.quasiMeasurePreserving_fst.ae hn0).mono fun z hz => by
      simp only [hGf, hΨ]
      simp_rw [cloudEnergy_eq_dilutedEnergy θ u z.1 hz z.2]
  have hmap : (pn.prod P).map Ψ = Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure l.toNNReal).prod (Measure.infinitePi fun _ : ℕ => ν)) :=
    map_cloud_clauses_eq ν mean l.toNNReal fun I => by simp [hmean]
  rw [← hmap, integral_map hΨm.aemeasurable hGm.aestronglyMeasurable,
    ← integral_congr_ae hae]
  exact (integral_prod _ hF).symm

end Identification


section Theorem

variable [LinearOrder ι] [Nonempty ι] [Fintype S] [Nonempty S] [MeasurableSpace S]
  [MeasurableSingletonClass S] {p : ℕ} {W : Type*} [MeasurableSpace W]

/-- **Theorem 6.5.1 (Franz-Leone bound) for the repository's diluted model.** The free energy per
site `N⁻¹ E log ∑_σ exp (dilutedEnergy ...)` of the model of `Model.lean` with the per-clause
disorder `⊗_I (Po(l) ⊗ ν^{⊗ℕ})` of `Disorder.lean`, `l C(N-1, p-1) = γ`, and `θ` of the product form
(6.117), is at most `V - (γ (p - 1) / p) E log ⟨exp θ⟩_X + 2 γ (∫ B) (p - 1) / N`, where `V` is the
free energy of one site with field counts `Po(γ)`. -/
theorem franzLeone_diluted_free_energy_le (hp : 0 < p) (Qab : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Qab] (Q : Measure W) [IsProbabilityMeasure Q]
    (f : W → S → ℝ) (m : W → ℝ) (j₀ : Fin p)
    (F : W → ℝ) (hA : ProductAssumptions (Qab.map Prod.snd) Q f m j₀ F)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab)
    {γ l : ℝ} (hγ : 0 ≤ γ) (hl : l * ((Fintype.card ι - 1).choose (p - 1) : ℝ) = γ) :
    (Fintype.card ι : ℝ)⁻¹ * ∫ ω, log (∑ σ, exp (dilutedEnergy p (productTheta f)
          (fun I => (ω I).1) (fun I => (ω I).2) σ))
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure l.toNNReal).prod (Measure.infinitePi fun _ : ℕ =>
            Qab.prod (Measure.pi fun _ : Fin p => Q))) ≤
      siteFreeEnergy (Qab.prod (Measure.pi fun _ : Fin p => Q))
          (productSite f m j₀) γ.toNNReal +
        (-(γ / p * (p - 1)) * (∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × (Fin p → W),
          log (1 + z.1 * ∏ j, m (z.2 j)) ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q)) +
          2 * γ * (∫ x, productBound f m j₀ x
            ∂Qab.prod (Measure.pi fun _ : Fin p => Q)) * (p - 1) /
            Fintype.card ι) := by
  have hbound := franzLeone_free_energy_le hp Qab Q f m j₀ F hA ha hla hγ hl
  have hθm : ∀ s, Measurable fun x => productTheta f x s := fun s =>
    measurable_pi_iff.1 (measurable_productTheta (p := p) f hA.measurable_f) s
  have hum := measurable_productSite f m j₀ hA.measurable_f hA.measurable_m
  have hBi := integrable_productBound Qab Q f m j₀ F hA ha hla
  have hθB : ∀ x s, |productTheta f x s| ≤ productBound f m j₀ x := fun x s =>
    (single_le_sum (f := fun s : Fin p → S => |productTheta f x s|) (fun _ _ => abs_nonneg _)
      (mem_univ s)).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
  have huB : ∀ x s, |productSite f m j₀ x s| ≤ productBound f m j₀ x := fun x s =>
    (single_le_sum (f := fun s : S => |productSite f m j₀ x s|) (fun _ _ => abs_nonneg _)
      (mem_univ s)).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _))
  rw [integral_log_sum_exp_cloudEnergy_one_eq (productTheta f) (productSite f m j₀) _
    (productBound f m j₀) hBi hθB huB hθm hum γ l] at hbound
  exact hbound

end Theorem

end DilutedModel

end SpinGlasses
