/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityCloudRatio
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinTransportLimit
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousCavityTransport
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.MeanContinuity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependenceSymmetric
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.TermsDensityField
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityTestFunctions
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiOptionMul
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEvent
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependenceTheorem

/-!
# Lemma 6.7.12: the cavity ratios of the cavity spin and the operator `T`

For observables `f_s(ε)` of the cavity spin, the decoupled cloud ratios `⟨U_s⟩_X / ⟨U⟩_X` of
the proof of Lemma 6.7.12 are the moments `∫ f_s Y dη` of the random density
`Y = fieldAt[η, θ, q, r, u, X]` of the operator `T` (6.137), with cavity densities `X` i.i.d.
with the law `μ_N` of the Gibbs density of one spin. Averaging over the Poisson number of terms
with mean `|C_a| lam_N → γ` gives the moments of `T_γ(μ_N)`.

## Main declarations

* `SpinGlasses.integral_pi_dilutedGibbs_cloud_eq`: one cloud weight, integrated.
* `SpinGlasses.integral_pi_dilutedGibbs_cloud_div_eq`: one ratio of cloud weights as a moment.
* `SpinGlasses.decoupledAt_cloud_eq_integral_termsDensityField`: the decoupled cloud ratios as
  moments.
* `SpinGlasses.integral_continuousSpinOperator_prod_eq`: the moments of `T_γ(μ)`.
* `SpinGlasses.MarkLawSymmetric.tendsto_integral_cavity_prod_div_sub_continuousSpinOperator`:
  Lemma 6.7.12.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.7.12.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function Filter Topology
open scoped NNReal ENNReal

universe u1

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T]

section Cloud

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {q r : ℕ} {θ : T → (Fin (q + 1) → ℝ) → ℝ}

omit [Fintype κ] [LinearOrder κ] in
/-- The cloud weight `exp ∑_k θ_{u_k}(σ_{k,·}, ε)` is jointly measurable. -/
theorem measurable_cloudWeight (hθm : Measurable (uncurry θ)) (u : Fin r → T) :
    Measurable fun p : (Fin r × Fin q → ℝ) × ℝ =>
      exp (∑ k, θ (u k) (Fin.snoc (α := fun _ => ℝ) (fun l => p.1 (k, l)) p.2)) := by
  have hθm' (t : T) : Measurable (θ t) := hθm.comp measurable_prodMk_left
  fun_prop

/-- **One cloud weight, integrated in the decoupled average.** For a bounded measurable `g`, the
decoupled average of `U(y) = ∫ g(ε) exp ∑_k θ_{u_k}(y_{k,·}, ε) dη` at the site `b` is
`∫ g(ε) ⟨exp ∑_k θ_{u_k}(σ_{k,·}, ε)⟩_X dη(ε)`, where under `⟨·⟩_X` the spins `σ_{k,l}` are
independent with the densities `X_{k,l}` of the spin `b` under the Gibbs measures of the slots
(the slot `∅` integrates out). -/
theorem integral_pi_dilutedGibbs_cloud_eq (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    (w : ℝ≥0) {g : ℝ → ℝ} (hg : Measurable g) (hgb : ∀ x, |g x| ≤ 1) (u : Fin r → T) (b : κ)
    (ω : Option (Fin r × Fin q) → {I : Finset κ // I.card = q + 1} → ℕ × (ℕ → T)) :
    ∫ τ : Option (Fin r × Fin q) → κ → ℝ, (∫ ε, g ε * exp (∑ k, θ (u k)
        (Fin.snoc (α := fun _ => ℝ) (fun l => τ (some (k, l)) b) ε)) ∂gaussianReal 0 w)
        ∂Measure.pi (fun c => dilutedGibbs (q + 1) θ w (ω c)) =
      ∫ ε, g ε * ∫ σ : Fin r × Fin q → ℝ, exp (∑ k, θ (u k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε))
        ∂Measure.pi (fun i => (gaussianReal 0 w).withDensity fun x => ENNReal.ofReal
          (gibbsSiteDensity (q + 1) θ (gaussianReal 0 w) (fun I => (ω (some i) I).1)
            (fun I => (ω (some i) I).2) b x)) ∂gaussianReal 0 w := by
  have hθmeas : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hprob : ∀ c, IsProbabilityMeasure (dilutedGibbs (q + 1) θ w (ω c)) := fun c =>
    isProbabilityMeasure_dilutedGibbs hθm hθ0 _
  set W : (Fin r × Fin q → ℝ) → ℝ → ℝ := fun σ ε => exp (∑ k, θ (u k)
    (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)) with hW
  have hWm : Measurable (uncurry W) := measurable_cloudWeight hθm u
  have hW1 : ∀ σ ε, ‖g ε * W σ ε‖ ≤ 1 := fun σ ε => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_mul (hgb ε) (exp_le_one_iff.2 (Finset.sum_nonpos fun k _ => hθ0 _ _))
      (exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  set H : (Fin r × Fin q → ℝ) → ℝ := fun σ => ∫ ε, g ε * W σ ε ∂gaussianReal 0 w with hH
  have hHm : Measurable H := by
    have : StronglyMeasurable (uncurry fun (σ : Fin r × Fin q → ℝ) ε => g ε * W σ ε) :=
      ((hg.comp measurable_snd).mul hWm).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  -- the slot `∅` integrates out
  have e1 := integral_pi_option_comp_some (fun c => dilutedGibbs (q + 1) θ w (ω c))
    (fun τ : Fin r × Fin q → κ → ℝ => H (fun i => τ i b))
  -- the spins at `b` have the densities `X`
  have hmap : (Measure.pi fun i => dilutedGibbs (q + 1) θ w (ω (some i))).map
      (fun τ : Fin r × Fin q → κ → ℝ => fun i => τ i b) =
      Measure.pi (fun i => (gaussianReal 0 w).withDensity fun x => ENNReal.ofReal
          (gibbsSiteDensity (q + 1) θ (gaussianReal 0 w) (fun I => (ω (some i) I).1)
            (fun I => (ω (some i) I).2) b x)) := by
    rw [Measure.pi_map_pi (fun i => (measurable_pi_apply b).aemeasurable)]
    congr 1
    funext i
    exact map_tilted_dilutedEnergy_eq_withDensity (Sθ := fun _ => 0) (gaussianReal 0 w) _ _
      hθmeas hθ0 b
  have hφm : Measurable fun τ : Fin r × Fin q → κ → ℝ => fun i => τ i b := by fun_prop
  rw [e1, ← integral_map hφm.aemeasurable hHm.aestronglyMeasurable, hmap]
  -- Fubini
  have : ∀ i, IsProbabilityMeasure ((gaussianReal 0 w).withDensity fun x => ENNReal.ofReal
      (gibbsSiteDensity (q + 1) θ (gaussianReal 0 w) (fun I => (ω (some i) I).1)
        (fun I => (ω (some i) I).2) b x)) := fun i =>
    TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
      (gibbsSiteDensity_mem (Sθ := fun _ => 0) (gaussianReal 0 w) _ _ hθmeas hθ0 b).1
      (gibbsSiteDensity_mem (Sθ := fun _ => 0) (gaussianReal 0 w) _ _ hθmeas hθ0 b).2
  rw [hH, integral_integral_swap (Integrable.of_bound
    ((hg.comp measurable_snd).mul hWm).aestronglyMeasurable 1 (ae_of_all _ fun p => hW1 _ _))]
  simp only [integral_const_mul]
  rfl

/-- **One ratio of cloud weights is a moment of the field.** For a bounded measurable `g`, the
ratio of the decoupled averages of `∫ g(ε) exp ∑_k θ_{u_k}(σ_{k,·}, ε) dη` and of the same weight
with `g = 1` is `∫ g Y dη`, where `Y` is the field (6.137) of the `r` terms at the Gibbs densities
of the spin `b` for the disorders of the slots. -/
theorem integral_pi_dilutedGibbs_cloud_div_eq (hθm : Measurable (uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (w : ℝ≥0) {g : ℝ → ℝ} (hg : Measurable g) (hgb : ∀ x, |g x| ≤ 1)
    (u : Fin r → T) (b : κ)
    (ω : Option (Fin r × Fin q) → {I : Finset κ // I.card = q + 1} → ℕ × (ℕ → T)) :
    (∫ τ : Option (Fin r × Fin q) → κ → ℝ, (∫ ε, g ε * exp (∑ k, θ (u k)
        (Fin.snoc (α := fun _ => ℝ) (fun l => τ (some (k, l)) b) ε)) ∂gaussianReal 0 w)
        ∂Measure.pi (fun c => dilutedGibbs (q + 1) θ w (ω c))) /
      (∫ τ : Option (Fin r × Fin q) → κ → ℝ, (∫ ε, 1 * exp (∑ k, θ (u k)
        (Fin.snoc (α := fun _ => ℝ) (fun l => τ (some (k, l)) b) ε)) ∂gaussianReal 0 w)
        ∂Measure.pi (fun c => dilutedGibbs (q + 1) θ w (ω c))) =
      ∫ ε, g ε * termsDensityField (gaussianReal 0 w) θ u (fun i =>
        gibbsSiteDensity (q + 1) θ (gaussianReal 0 w) (fun I => (ω (some i) I).1)
          (fun I => (ω (some i) I).2) b) ε ∂gaussianReal 0 w := by
  have hmem (i : Fin r × Fin q) := gibbsSiteDensity_mem (θ := θ) (Sθ := fun _ => 0)
    (gaussianReal 0 w) (fun I => (ω (some i) I).1) (fun I => (ω (some i) I).2)
    (fun t => hθm.comp measurable_prodMk_left) hθ0 b
  have hae := coeFn_normalizedProductAverage (η := gaussianReal 0 w)
    (W := fun (σ : Fin r × Fin q → ℝ) ε =>
      exp (∑ k, θ (u k) (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)))
    (measurable_cloudWeight hθm u) (fun _ _ => exp_pos _) (M := 1)
    (fun _ _ => exp_le_one_iff.2 (Finset.sum_nonpos fun k _ => hθ0 _ _))
    (fun i => (hmem i).1) fun i => (hmem i).2
  rw [integral_pi_dilutedGibbs_cloud_eq hθm hθ0 w hg hgb u b ω,
    integral_pi_dilutedGibbs_cloud_eq hθm hθ0 w measurable_const (fun _ => by simp) u b ω]
  simp only [termsDensityField, clipDensity_of_mem (hmem _), one_mul]
  rw [integral_congr_ae (hae.mono fun ε hε => congrArg (g ε * ·) hε)]
  simp only [mul_div_assoc', integral_div]

end Cloud

section Moments

variable {w : ℝ≥0} [MeasurableSpace (Lp ℝ 1 (gaussianReal 0 w))]
  [BorelSpace (Lp ℝ 1 (gaussianReal 0 w))]

/-- **The decoupled cloud ratios are moments of the field (proof of Lemma 6.7.12).** For
`φ_∅ = 1` and `φ_s(x, ε) = f_s(ε)`, the decoupled quantity of `∏_s y_s / y_∅` for the cloud of `r`
terms with marks `u` is the mean of `∏_s ∫ f_s Y dη`, where `Y` is the field (6.137) of the
`r` terms with cavity densities `X` i.i.d. with the law `μ = siteLaw[η, θ, ν, lam, b]` of the
Gibbs density of one spin. -/
theorem decoupledAt_cloud_eq_integral_termsDensityField {κ : Type*} [Fintype κ] [LinearOrder κ]
    {q r : ℕ} {θ : T → (Fin (q + 1) → ℝ) → ℝ} (hθm : Measurable (uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0)
    {R : Type*} [Fintype R] {f : R → ℝ → ℝ} (hf : ∀ s, Measurable (f s))
    (hfb : ∀ s x, |f s x| ≤ 1) (u : Fin r → T) (b : κ) :
    decoupledAt (q + 1) θ w (dilutedDisorder κ (q + 1) ν lam)
        (fun j y => ∫ ε, Option.elim j 1 (fun s => f s ε) * exp (∑ k, θ (u k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w)
        (fun y => ∏ s, y (some s) / y none) (fun _ => b) =
      ∫ X : Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w),
        ∏ s, ∫ ε, f s ε * termsDensityField (gaussianReal 0 w) θ u X ε ∂gaussianReal 0 w
        ∂Measure.pi fun _ => siteLaw[gaussianReal 0 w, θ, ν, lam, b] := by
  have hYm : Measurable fun ω : {I : Finset κ // I.card = q + 1} → ℕ × (ℕ → T) =>
      gibbsSiteDensity (q + 1) θ (gaussianReal 0 w) (fun I => (ω I).1) (fun I => (ω I).2) b :=
    (measurable_pi_apply b).comp
      (measurable_gibbsSiteDensity (Sθ := fun _ => 0) (gaussianReal 0 w) hθm hθ0)
  have hGm : Measurable fun X : Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w) =>
      ∏ s, ∫ ε, f s ε * termsDensityField (gaussianReal 0 w) θ u X ε ∂gaussianReal 0 w :=
    (continuous_prod_integral_mul (fun s => (hf s).aestronglyMeasurable) hfb).measurable.comp
      (measurable_termsDensityField (Sθ := fun _ => 0) _ hθm hθ0 measurable_const measurable_id)
  have h := integral_pi_option_comp_some (fun _ => dilutedDisorder κ (q + 1) ν lam)
    fun ω' : Fin r × Fin q → {I : Finset κ // I.card = q + 1} → ℕ × (ℕ → T) =>
      ∏ s, ∫ ε, f s ε * termsDensityField (gaussianReal 0 w) θ u (fun i =>
        gibbsSiteDensity (q + 1) θ (gaussianReal 0 w) (fun I => (ω' i I).1)
          (fun I => (ω' i I).2) b) ε ∂gaussianReal 0 w
  refine (integral_congr_ae (ae_of_all _ fun ω => Finset.prod_congr rfl fun s _ =>
    integral_pi_dilutedGibbs_cloud_div_eq hθm hθ0 w (hf s) (hfb s) u b ω)).trans (h.trans ?_)
  have hπ := Measure.pi_map_pi (μ := fun _ : Fin r × Fin q => dilutedDisorder κ (q + 1) ν lam)
    fun _ => hYm.aemeasurable
  rw [← hπ]
  exact (integral_map (measurable_pi_iff.2 fun i => hYm.comp
    (measurable_pi_apply i)).aemeasurable hGm.aestronglyMeasurable).symm

end Moments

/-- **The moments of `T_γ(μ)`.** For a law `μ` of densities, the mean of `∏_s ∫ f_s Y dη` under
`T_γ(μ)` is the Poisson mixture over the number `r` of terms of the mean, over the marks
`u ~ ν^r` and the cavity densities `X ~ μ^{r × q}`, of the moments of the field of the `r` terms. -/
theorem integral_continuousSpinOperator_prod_eq {α : Type*} [MeasurableSpace α] (η : Measure α)
    [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
    [SecondCountableTopology (Lp ℝ 1 η)] {q : ℕ} {θ : T → (Fin (q + 1) → α) → ℝ}
    {Sθ : T → ℝ} (hθm : Measurable (uncurry θ)) (hθ : ∀ t s, θ t s ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν] (γ : ℝ≥0) (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) {R : Type*} [Fintype R] {f : R → α → ℝ}
    (hf : ∀ s, Measurable (f s)) (hfb : ∀ s x, |f s x| ≤ 1) :
    ∫ Y, ∏ s, ∫ ε, f s ε * Y ε ∂η ∂continuousSpinOperator η θ ν γ μ =
      ∫ r, ∫ u : Fin r → T, ∫ X : Fin r × Fin q → Lp ℝ 1 η,
        ∏ s, ∫ ε, f s ε * termsDensityField η θ u X ε ∂η
        ∂Measure.pi (fun _ => μ) ∂Measure.pi (fun _ => ν) ∂poissonMeasure γ := by
  have hHc := continuous_prod_integral_mul (η := η) (fun s => (hf s).aestronglyMeasurable) hfb
  have hfield := measurable_fieldAt_clip η hθm hθ
  have hb {r : ℕ} (u : Fin r → T) (X : Fin r × Fin q → Lp ℝ 1 η) :
      ‖∏ s, ∫ ε, f s ε * termsDensityField η θ u X ε ∂η‖ ≤ 1 := by
    have h := termsDensityField_mem η (fun s => hθm.comp measurable_prodMk_left) hθ u X
    exact abs_prod_integral_mul_le_one hfb h.1 h.2
  have hint : Integrable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) => ∏ s, ∫ ε, f s ε *
      fieldAt[η, θ, q, p.1, p.2.1, fun i => clipDensity η (p.2.2 i)] ε ∂η)
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => μ))) :=
    .of_bound (hHc.measurable.comp hfield).aestronglyMeasurable 1 (ae_of_all _ fun p => hb _ _)
  rw [continuousSpinOperator_eq_map_clip η ν γ μ hμ,
    integral_map hfield.aemeasurable hHc.aestronglyMeasurable, integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  have hΦ := Measure.measurePreserving_infinitePi_prod_infinitePi_prefix ν μ r q
  have hGm : Measurable fun p : (Fin r → T) × (Fin r × Fin q → Lp ℝ 1 η) =>
      ∏ s, ∫ ε, f s ε * termsDensityField η θ p.1 p.2 ε ∂η :=
    hHc.measurable.comp (measurable_termsDensityField η hθm hθ measurable_fst measurable_snd)
  have h := integral_map (μ := (Measure.infinitePi fun _ : ℕ => ν).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => μ)) hΦ.measurable.aemeasurable hGm.aestronglyMeasurable
  rw [hΦ.map_eq, integral_prod _ (Integrable.of_bound hGm.aestronglyMeasurable 1
    (ae_of_all _ fun p => hb _ _))] at h
  exact h.symm

variable {w : ℝ≥0} [MeasurableSpace (Lp ℝ 1 (gaussianReal 0 w))]
  [BorelSpace (Lp ℝ 1 (gaussianReal 0 w))]

/-- **Lemma 6.7.12.** In the setting of (6.216), for continuous `f_s` with `|f_s| ≤ 1` and a
Poisson rate with `lam_N * C(|ι N| - 1, q) → γ` (the mean number of clauses through the cavity
site), the mean of the cavity ratios `∏_s ⟨Av f_s(ε) ℰ⟩ / ⟨Av ℰ⟩` minus the moment
`E ∏_s ∫ f_s Y dη` of `Y ~ T_γ(μ_N)` tends to `0`, where `μ_N` is the law of the Gibbs density of
the spin `b_N` of the system without the cavity site. -/
theorem MarkLawSymmetric.tendsto_integral_cavity_prod_div_sub_continuousSpinOperator
    {ι : ℕ → Type u1} [∀ N, Fintype (ι N)] [∀ N, LinearOrder (ι N)] {q : ℕ} (hq : 1 ≤ q)
    {θ : T → (Fin (q + 1) → ℝ) → ℝ} {A : ℝ≥0} (hθm : ∀ s, Measurable fun t => θ t s)
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) (hsym : MarkLawSymmetric (q + 1) θ ν)
    (hw : w ≠ 0) {R : Type*} [Fintype R] {f : R → ℝ → ℝ} (hf : ∀ s, Continuous (f s))
    (hfb : ∀ s x, |f s x| ≤ 1) (a b : ∀ N, ι N) (ha : ∀ N j, j ≤ a N)
    (hb : ∀ N, b N ∉ ({a N} : Finset (ι N)))
    (hcard : Tendsto (fun N => Fintype.card (ι N)) atTop atTop) (lam : ℕ → ℝ≥0) {γ : ℝ≥0}
    (hrate : Tendsto (fun N => lam N * ((Fintype.card (ι N) - 1).choose q : ℝ≥0)) atTop
      (𝓝 γ)) :
    Tendsto (fun N =>
      ∫ z : ({I : {I : Finset (ι N) // I.card = q + 1} // ¬ Disjoint I.val {a N}} → ℕ × (ℕ → T)) ×
          ({J : Finset {j // j ∉ ({a N} : Finset (ι N))} // J.card = q + 1} → ℕ × (ℕ → T)),
        ∏ s, (∫ σ, f s (σ (a N)) * exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.val {a N} then 0
              else (glueDisorder (q + 1) {a N} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a N} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a N} (fun J => (z.2 J).1)
            (fun J => (z.2 J).2)) /
          ∫ σ, exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.val {a N} then 0
              else (glueDisorder (q + 1) {a N} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a N} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a N} (fun J => (z.2 J).1)
            (fun J => (z.2 J).2)
        ∂((Measure.pi fun _ : {I : {I : Finset (ι N) // I.card = q + 1} //
              ¬ Disjoint I.val {a N}} =>
            (poissonMeasure (lam N)).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {J : Finset {j // j ∉ ({a N} : Finset (ι N))} // J.card = q + 1} =>
            (poissonMeasure (lam N)).prod (Measure.infinitePi fun _ : ℕ => ν))) -
      ∫ Y, ∏ s, ∫ ε, f s ε * Y ε ∂gaussianReal 0 w
        ∂continuousSpinOperator (gaussianReal 0 w) θ ν γ
          siteLaw[gaussianReal 0 w, θ, ν, lam N,
            (⟨b N, hb N⟩ : {j // j ∉ ({a N} : Finset (ι N))})]) atTop (𝓝 0) := by
  have hθjoint := measurable_uncurry_of_abs_sub_le hθm hA
  have hfm : ∀ s, Measurable (f s) := fun s => (hf s).measurable
  obtain ⟨γ₀, hγ₀⟩ := hrate.bddAbove_range
  have h := tendsto_integral_cavity_prod_div_sub_decoupledAt_cloud hq hθm hθc hA hθ0 ν hM hsym
    hw (φ := fun j _ ε => Option.elim j 1 (fun s => f s ε))
    (fun j => by
      cases j with
      | none => exact continuous_const
      | some s => exact (hf s).comp continuous_snd)
    (fun _ _ => rfl)
    (fun j x ε => by
      cases j with
      | none => simp
      | some s => exact hfb s ε)
    a b ha hb hcard lam (fun N => hγ₀ ⟨N, rfl⟩)
  -- the law of the cavity densities, and the common integrand over the number of terms
  set μ : ℕ → Measure (Lp ℝ 1 (gaussianReal 0 w)) := fun N =>
    siteLaw[gaussianReal 0 w, θ, ν, lam N, (⟨b N, hb N⟩ : {j // j ∉ ({a N} : Finset (ι N))})]
    with hμ
  have (N : ℕ) : IsProbabilityMeasure (μ N) :=
    isProbabilityMeasure_siteLaw (Sθ := fun _ => 0) _ hθjoint hθ0 ν (lam N) _
  set Φ : ℕ → ℕ → ℝ := fun N r => ∫ u : Fin r → T,
    ∫ X : Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w),
      ∏ s, ∫ ε, f s ε * termsDensityField (gaussianReal 0 w) θ u X ε ∂gaussianReal 0 w
      ∂Measure.pi (fun _ => μ N) ∂Measure.pi (fun _ => ν) with hΦ
  have hΦb (N r : ℕ) : ‖Φ N r‖ ≤ 1 :=
    abs_integral_le_of_forall_abs_le _ fun u => abs_integral_le_of_forall_abs_le _ fun X => by
      have h := termsDensityField_mem (Sθ := fun _ => 0) (gaussianReal 0 w)
        (fun s => hθjoint.comp measurable_prodMk_left) hθ0 u X
      exact abs_prod_integral_mul_le_one hfb h.1 h.2
  have hT (N : ℕ) := integral_continuousSpinOperator_prod_eq (Sθ := fun _ => 0)
    (gaussianReal 0 w) hθjoint hθ0 ν γ (μ N) (siteLaw_setOf_ae_nonneg_integral_eq_one
      (Sθ := fun _ => 0) _ hθjoint hθ0 ν (lam N) _) hfm hfb
  have h2 := h.add (tendsto_integral_poissonMeasure_sub_of_tendsto hΦb hrate)
  rw [add_zero] at h2
  refine h2.congr fun N => ?_
  have hc : Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} // ¬ Disjoint I.val {a N}} =
      (Fintype.card (ι N) - 1).choose q := by
    convert card_clause_not_disjoint_singleton (ι := ι N) q (a N)
  refine (congrArg₂ (· + ·) (congrArg (_ - ·) (integral_congr_ae (ae_of_all _ fun r =>
    integral_congr_ae (ae_of_all _ fun u =>
      decoupledAt_cloud_eq_integral_termsDensityField hθjoint hθ0 ν (lam N) hfm hfb u _))))
    (congrArg (_ - ·) (hT N).symm)).trans ?_
  simp only [hc, mul_comm _ (lam N), Option.elim_some, Option.elim_none, one_mul]
  exact sub_add_sub_cancel (_ : ℝ) _ _

end SpinGlasses
