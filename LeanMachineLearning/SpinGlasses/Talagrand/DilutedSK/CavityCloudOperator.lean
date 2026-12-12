/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityCloudRatio
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinTransportLimit
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousCavityTransport
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.MeanContinuity

/-!
# Lemma 6.7.12: the cavity ratios of the cavity spin and the operator `T`

For observables `f_s(ε)` of the cavity spin, the decoupled cloud ratios `⟨U_s⟩_X / ⟨U⟩_X` of
the proof of Lemma 6.7.12 are the moments `∫ f_s Y dη` of the random density
`Y = fieldAt[η, θ, q, r, u, X]` of the operator `T` (6.137), with cavity densities `X` i.i.d.
with the law `μ_N` of the Gibbs density of one spin. Averaging over the Poisson number of terms
with mean `|C_a| lam_N → γ` gives the moments of `T_γ(μ_N)`.

## Main declarations

* `SpinGlasses.integral_pi_dilutedGibbs_cloud_eq`: one cloud weight, integrated.
* `SpinGlasses.decoupledAt_cloud_eq_integral_fieldAt`: the decoupled cloud ratios as moments.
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
  refine measurable_exp.comp (Finset.measurable_sum _ fun k _ => ?_)
  have hs : Measurable fun p : (Fin r × Fin q → ℝ) × ℝ =>
      ((fun l => p.1 (k, l), p.2) : (Fin q → ℝ) × ℝ) :=
    (measurable_pi_iff.2 fun l => (measurable_pi_apply (k, l)).comp measurable_fst).prodMk
      measurable_snd
  exact hθm.comp (f := fun p : (Fin r × Fin q → ℝ) × ℝ =>
    (u k, (Fin.snoc (α := fun _ => ℝ) (fun l => p.1 (k, l)) p.2 : Fin (q + 1) → ℝ)))
    (measurable_const.prodMk (measurable_finSnoc_pair.comp hs))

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
  have e1 : ∫ τ : Option (Fin r × Fin q) → κ → ℝ, (∫ ε, g ε * exp (∑ k, θ (u k)
        (Fin.snoc (α := fun _ => ℝ) (fun l => τ (some (k, l)) b) ε)) ∂gaussianReal 0 w)
        ∂Measure.pi (fun c => dilutedGibbs (q + 1) θ w (ω c)) =
      ∫ τ : Fin r × Fin q → κ → ℝ, H (fun i => τ i b)
        ∂Measure.pi (fun i => dilutedGibbs (q + 1) θ w (ω (some i))) := by
    have := integral_pi_option_mul (fun c => dilutedGibbs (q + 1) θ w (ω c))
      (fun τ : Fin r × Fin q → κ → ℝ => H (fun i => τ i b)) (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
    exact this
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
    isProbabilityMeasure_withDensity_ofReal_lp
      (gibbsSiteDensity_mem (Sθ := fun _ => 0) (gaussianReal 0 w) _ _ hθmeas hθ0 b).1
      (gibbsSiteDensity_mem (Sθ := fun _ => 0) (gaussianReal 0 w) _ _ hθmeas hθ0 b).2
  rw [hH, integral_integral_swap (Integrable.of_bound
    ((hg.comp measurable_snd).mul hWm).aestronglyMeasurable 1 (ae_of_all _ fun p => hW1 _ _))]
  simp only [integral_const_mul]
  rfl

end Cloud

section Moments

variable {w : ℝ≥0} [MeasurableSpace (Lp ℝ 1 (gaussianReal 0 w))]
  [BorelSpace (Lp ℝ 1 (gaussianReal 0 w))]

/-- The moments `∏_s ∫ f_s Y dη` of the field `Y` of `r` clauses with marks `u` and clipped cavity
densities `X` are jointly measurable in `(u, X)`. -/
theorem measurable_prod_integral_mul_normalizedProductAverage {q r : ℕ}
    {θ : T → (Fin (q + 1) → ℝ) → ℝ} (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    {R : Type*} [Fintype R] {f : R → ℝ → ℝ} (hf : ∀ s, Measurable (f s))
    (hfb : ∀ s x, |f s x| ≤ 1) :
    Measurable fun p : (Fin r → T) × (Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w)) =>
      ∏ s, ∫ ε, f s ε * normalizedProductAverage (gaussianReal 0 w)
        (fun σ ε => exp (∑ k, θ (p.1 k) (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)))
        (fun i => clipDensity (gaussianReal 0 w) (p.2 i)) ε ∂gaussianReal 0 w := by
  have hWm : Measurable fun p : (Fin r → T) × (Fin r × Fin q → ℝ) × ℝ =>
      exp (∑ k, θ (p.1 k) (Fin.snoc (α := fun _ => ℝ) (fun l => p.2.1 (k, l)) p.2.2)) := by
    refine measurable_exp.comp (Finset.measurable_sum _ fun k _ => ?_)
    have hs : Measurable fun p : (Fin r → T) × (Fin r × Fin q → ℝ) × ℝ =>
        ((fun l => p.2.1 (k, l), p.2.2) : (Fin q → ℝ) × ℝ) :=
      (measurable_pi_iff.2 fun l => (measurable_pi_apply (k, l)).comp
        (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
    exact hθm.comp (f := fun p : (Fin r → T) × (Fin r × Fin q → ℝ) × ℝ =>
      (p.1 k, (Fin.snoc (α := fun _ => ℝ) (fun l => p.2.1 (k, l)) p.2.2 : Fin (q + 1) → ℝ)))
      (((measurable_pi_apply k).comp measurable_fst).prodMk (measurable_finSnoc_pair.comp hs))
  have hnpa := measurable_normalizedProductAverage_subtype_of_pos (η := gaussianReal 0 w)
    (Θ := Fin r → T) (M := fun _ => 1) (W := fun u σ ε => exp (∑ k, θ (u k)
      (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε))) hWm (fun _ _ _ => exp_pos _)
    (fun _ _ _ => exp_le_one_iff.2 (Finset.sum_nonpos fun k _ => hθ0 _ _))
  have hclip : Measurable fun p : (Fin r → T) × (Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w)) =>
      (p.1, fun i => (⟨clipDensity (gaussianReal 0 w) (p.2 i), clipDensity_mem _ _⟩ :
        {f : Lp ℝ 1 (gaussianReal 0 w) // 0 ≤ᵐ[gaussianReal 0 w] f ∧
          ∫ x, f x ∂gaussianReal 0 w = 1})) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
      (measurable_clipDensity.comp ((measurable_pi_apply i).comp measurable_snd)).subtype_mk)
  refine Finset.measurable_prod _ fun s _ => ?_
  have hc : Continuous fun Z : Lp ℝ 1 (gaussianReal 0 w) => ∫ ε, f s ε * Z ε ∂gaussianReal 0 w :=
    (LipschitzWith.of_dist_le_mul fun Z Z' => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      exact abs_integral_mul_sub_le (hf s).aestronglyMeasurable (hfb s) Z Z').continuous
  have h3 : Measurable fun p : (Fin r → T) × (Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w)) =>
      normalizedProductAverage (gaussianReal 0 w)
        (fun σ ε => exp (∑ k, θ (p.1 k) (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)))
        (fun i => clipDensity (gaussianReal 0 w) (p.2 i)) := by
    have h4 := hnpa.comp hclip
    rw [Function.comp_def] at h4
    exact h4
  exact hc.measurable.comp h3

/-- **The decoupled cloud ratios are moments of the field (proof of Lemma 6.7.12).** For
`φ_∅ = 1` and `φ_s(x, ε) = f_s(ε)`, the decoupled quantity of `∏_s y_s / y_∅` for the cloud of `r`
terms with marks `u` is the mean of `∏_s ∫ f_s Y dη`, where `Y` is the field (6.137) of the
`r` terms with cavity densities `X` i.i.d. with the law `μ = siteLaw[η, θ, ν, lam, b]` of the
Gibbs density of one spin. -/
theorem decoupledAt_cloud_eq_integral_fieldAt {κ : Type*} [Fintype κ] [LinearOrder κ]
    {q r : ℕ} {θ : T → (Fin (q + 1) → ℝ) → ℝ} (hθm : Measurable (uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0)
    {R : Type*} [Fintype R] {f : R → ℝ → ℝ} (hf : ∀ s, Measurable (f s))
    (hfb : ∀ s x, |f s x| ≤ 1) (u : Fin r → T) (b : κ) :
    decoupledAt (q + 1) θ w (dilutedDisorder κ (q + 1) ν lam)
        (fun j y => ∫ ε, Option.elim j 1 (fun s => f s ε) * exp (∑ k, θ (u k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w)
        (fun y => ∏ s, y (some s) / y none) (fun _ => b) =
      ∫ X : Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w),
        ∏ s, ∫ ε, f s ε * normalizedProductAverage (gaussianReal 0 w)
          (fun σ ε => exp (∑ k, θ (u k) (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)))
          (fun i => clipDensity (gaussianReal 0 w) (X i)) ε ∂gaussianReal 0 w
        ∂Measure.pi fun _ => siteLaw[gaussianReal 0 w, θ, ν, lam, b] := by
  have hθmeas : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  set G : (Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w)) → ℝ := fun X =>
    ∏ s, ∫ ε, f s ε * normalizedProductAverage (gaussianReal 0 w)
      (fun σ ε => exp (∑ k, θ (u k) (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)))
      (fun i => clipDensity (gaussianReal 0 w) (X i)) ε ∂gaussianReal 0 w with hG
  have hGm : Measurable G := by
    have h := (measurable_prod_integral_mul_normalizedProductAverage (w := w) (r := r) (q := q)
      hθm hθ0 hf hfb).comp (measurable_prodMk_left (x := u))
    rw [Function.comp_def] at h
    exact h
  set Y : ({I : Finset κ // I.card = q + 1} → ℕ × (ℕ → T)) → Lp ℝ 1 (gaussianReal 0 w) :=
    fun ω => gibbsSiteDensity (q + 1) θ (gaussianReal 0 w) (fun I => (ω I).1)
      (fun I => (ω I).2) b with hY
  have hYm : Measurable Y := (measurable_pi_apply b).comp
    (measurable_gibbsSiteDensity (Sθ := fun _ => 0) (gaussianReal 0 w) hθm hθ0)
  have hYmem : ∀ ω, 0 ≤ᵐ[gaussianReal 0 w] Y ω ∧ ∫ x, Y ω x ∂gaussianReal 0 w = 1 := fun ω =>
    gibbsSiteDensity_mem (Sθ := fun _ => 0) (gaussianReal 0 w) _ _ hθmeas hθ0 b
  set W : (Fin r × Fin q → ℝ) → ℝ → ℝ := fun σ ε => exp (∑ k, θ (u k)
    (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)) with hW
  have hWm : Measurable fun p : (Fin r × Fin q → ℝ) × ℝ => W p.1 p.2 := measurable_cloudWeight hθm u
  have hW1 : ∀ σ ε, W σ ε ≤ 1 := fun σ ε =>
    exp_le_one_iff.2 (Finset.sum_nonpos fun k _ => hθ0 _ _)
  -- the ratio for one realization of the slots
  have hpt : ∀ ω : Option (Fin r × Fin q) → {I : Finset κ // I.card = q + 1} → ℕ × (ℕ → T),
      ∏ s, (∫ τ : Option (Fin r × Fin q) → κ → ℝ, (∫ ε, Option.elim (some s) 1
          (fun s => f s ε) * exp (∑ k, θ (u k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => τ (some (k, l)) b) ε)) ∂gaussianReal 0 w)
          ∂Measure.pi fun c => dilutedGibbs (q + 1) θ w (ω c)) /
        ∫ τ : Option (Fin r × Fin q) → κ → ℝ, (∫ ε, Option.elim none 1
          (fun s => f s ε) * exp (∑ k, θ (u k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => τ (some (k, l)) b) ε)) ∂gaussianReal 0 w)
          ∂Measure.pi (fun c => dilutedGibbs (q + 1) θ w (ω c)) =
      G (fun i => Y (ω (some i))) := fun ω => by
    have h0 := integral_pi_dilutedGibbs_cloud_eq hθm hθ0 w (g := fun _ => 1) measurable_const
      (fun _ => by simp) u b ω
    have hX0 : ∀ i, 0 ≤ᵐ[gaussianReal 0 w] Y (ω (some i)) := fun i => (hYmem _).1
    have hX1 : ∀ i, ∫ x, Y (ω (some i)) x ∂gaussianReal 0 w = 1 := fun i => (hYmem _).2
    have hclip : (fun i => clipDensity (gaussianReal 0 w) (Y (ω (some i)))) =
        fun i => Y (ω (some i)) := funext fun i => clipDensity_of_mem (hYmem _)
    have hae := coeFn_normalizedProductAverage hWm (fun _ _ => exp_pos _) hW1 hX0 hX1
    refine Finset.prod_congr rfl fun s _ => ?_
    have hs := integral_pi_dilutedGibbs_cloud_eq hθm hθ0 w (hf s) (hfb s) u b ω
    simp only [Option.elim] at h0 hs ⊢
    rw [hs, h0, hclip]
    simp only [one_mul]
    rw [integral_congr_ae (hae.mono fun ε hε => congrArg (f s ε * ·) hε)]
    simp only [mul_div_assoc', integral_div]
    rfl
  rw [decoupledAt]
  refine (integral_congr_ae (ae_of_all _ hpt)).trans ?_
  have e1 := integral_pi_option_mul (fun _ => dilutedDisorder κ (q + 1) ν lam)
    (fun ω' : Fin r × Fin q → {I : Finset κ // I.card = q + 1} → ℕ × (ℕ → T) =>
      G (fun i => Y (ω' i))) (fun _ => (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at e1
  have hφm : Measurable fun ω' : Fin r × Fin q → {I : Finset κ // I.card = q + 1} → ℕ × (ℕ → T) =>
      fun i => Y (ω' i) := measurable_pi_iff.2 fun i => hYm.comp (measurable_pi_apply i)
  rw [e1, ← integral_map hφm.aemeasurable hGm.aestronglyMeasurable,
    Measure.pi_map_pi (fun i => hYm.aemeasurable)]

omit [MeasurableSpace (Lp ℝ 1 (gaussianReal 0 w))] [BorelSpace (Lp ℝ 1 (gaussianReal 0 w))] in
/-- The moments `∏_s ∫ f_s Y dη` of a density `Y` lie in `[-1, 1]` when `|f_s| ≤ 1`. -/
theorem abs_prod_integral_mul_le_one {R : Type*} [Fintype R] {f : R → ℝ → ℝ}
    (hf : ∀ s, Measurable (f s)) (hfb : ∀ s x, |f s x| ≤ 1) {Y : Lp ℝ 1 (gaussianReal 0 w)}
    (hY0 : 0 ≤ᵐ[gaussianReal 0 w] Y) (hY1 : ∫ x, Y x ∂gaussianReal 0 w = 1) :
    |∏ s, ∫ ε, f s ε * Y ε ∂gaussianReal 0 w| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun s _ => abs_nonneg _) fun s _ =>
    abs_integral_mul_le_one (hf s).aestronglyMeasurable (hfb s) hY0 hY1

omit [MeasurableSpace (Lp ℝ 1 (gaussianReal 0 w))] [BorelSpace (Lp ℝ 1 (gaussianReal 0 w))] in
/-- The moments of the field of `r` terms with clipped cavity densities lie in `[-1, 1]`. -/
theorem abs_prod_integral_mul_normalizedProductAverage_le_one {q r : ℕ}
    {θ : T → (Fin (q + 1) → ℝ) → ℝ} (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    {R : Type*} [Fintype R] {f : R → ℝ → ℝ} (hf : ∀ s, Measurable (f s))
    (hfb : ∀ s x, |f s x| ≤ 1) (u : Fin r → T) (X : Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w)) :
    |∏ s, ∫ ε, f s ε * normalizedProductAverage (gaussianReal 0 w)
      (fun σ ε => exp (∑ k, θ (u k) (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)))
      (fun i => clipDensity (gaussianReal 0 w) (X i)) ε ∂gaussianReal 0 w| ≤ 1 := by
  have hWm := measurable_cloudWeight hθm u
  have hW0 : ∀ (σ : Fin r × Fin q → ℝ) (ε : ℝ),
      0 < exp (∑ k, θ (u k) (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)) :=
    fun _ _ => exp_pos _
  have hW1 : ∀ (σ : Fin r × Fin q → ℝ) (ε : ℝ),
      exp (∑ k, θ (u k) (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)) ≤ 1 :=
    fun _ _ => exp_le_one_iff.2 (Finset.sum_nonpos fun k _ => hθ0 _ _)
  exact abs_prod_integral_mul_le_one hf hfb
    (normalizedProductAverage_nonneg hWm hW0 hW1 (fun i => (clipDensity_mem _ _).1)
      (fun i => (clipDensity_mem _ _).2))
    (integral_normalizedProductAverage hWm hW0 hW1 (fun i => (clipDensity_mem _ _).1)
      (fun i => (clipDensity_mem _ _).2))

/-- **The moments of `T_γ(μ)`.** For a law `μ` of densities, the mean of `∏_s ∫ f_s Y dη` under
`T_γ(μ)` is the Poisson mixture over the number `r` of terms of the mean, over the marks
`u ~ ν^r` and the cavity densities `X ~ μ^{r × q}`, of the moments of the field of the `r` terms. -/
theorem integral_continuousSpinOperator_prod_eq {q : ℕ} {θ : T → (Fin (q + 1) → ℝ) → ℝ}
    (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T)
    [IsProbabilityMeasure ν] (γ : ℝ≥0) (μ : Measure (Lp ℝ 1 (gaussianReal 0 w)))
    [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[gaussianReal 0 w] f ∧ ∫ x, f x ∂gaussianReal 0 w = 1} = 1)
    {R : Type*} [Fintype R] {f : R → ℝ → ℝ} (hf : ∀ s, Measurable (f s))
    (hfb : ∀ s x, |f s x| ≤ 1) :
    ∫ Y, ∏ s, ∫ ε, f s ε * Y ε ∂gaussianReal 0 w
        ∂continuousSpinOperator (gaussianReal 0 w) θ ν γ μ =
      ∫ r, ∫ u : Fin r → T, ∫ X : Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w),
        ∏ s, ∫ ε, f s ε * normalizedProductAverage (gaussianReal 0 w)
          (fun σ ε => exp (∑ k, θ (u k) (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)))
          (fun i => clipDensity (gaussianReal 0 w) (X i)) ε ∂gaussianReal 0 w
        ∂Measure.pi (fun _ => μ) ∂Measure.pi (fun _ => ν) ∂poissonMeasure γ := by
  have hθmeas : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  set H : Lp ℝ 1 (gaussianReal 0 w) → ℝ := fun Y => ∏ s, ∫ ε, f s ε * Y ε ∂gaussianReal 0 w
    with hH
  have hHc : Continuous H := continuous_finsetProd _ fun s _ =>
    (LipschitzWith.of_dist_le_mul fun Z Z' => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      exact abs_integral_mul_sub_le (hf s).aestronglyMeasurable (hfb s) Z Z').continuous
  have hfield : Measurable fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 (gaussianReal 0 w))) =>
      fieldAt[gaussianReal 0 w, θ, q, p.1, p.2.1,
        fun i => clipDensity (gaussianReal 0 w) (p.2.2 i)] := by
    refine measurable_from_prod_countable_right fun r => ?_
    have h := (measurable_continuousSpinField_subtype_of_le (η := gaussianReal 0 w)
      (Sθ := fun _ => 0) hθm hθ0 r).comp (f := fun p : (ℕ → T) × (ℕ × ℕ →
        Lp ℝ 1 (gaussianReal 0 w)) => (p.1, fun i =>
          (⟨clipDensity (gaussianReal 0 w) (p.2 i), clipDensity_mem _ _⟩ :
            {f : Lp ℝ 1 (gaussianReal 0 w) // 0 ≤ᵐ[gaussianReal 0 w] f ∧
              ∫ x, f x ∂gaussianReal 0 w = 1})))
      (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
        (measurable_clipDensity.comp ((measurable_pi_apply i).comp measurable_snd)).subtype_mk))
    rw [Function.comp_def] at h
    exact h
  have hb : ∀ p : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 (gaussianReal 0 w))),
      ‖H (fieldAt[gaussianReal 0 w, θ, q, p.1, p.2.1,
        fun i => clipDensity (gaussianReal 0 w) (p.2.2 i)])‖ ≤ 1 := fun p => by
    have hm := continuousSpinField_mem_of_le (η := gaussianReal 0 w) (Sθ := fun _ => 0) hθmeas
      hθ0 p.1 p.2.1 (X := fun i => clipDensity (gaussianReal 0 w) (p.2.2 i))
      (fun i => (clipDensity_mem _ _).1) (fun i => (clipDensity_mem _ _).2)
    exact (Real.norm_eq_abs _).le.trans (abs_prod_integral_mul_le_one hf hfb hm.1 hm.2)
  rw [continuousSpinOperator_eq_map_clip (gaussianReal 0 w) ν γ μ hμ,
    integral_map hfield.aemeasurable hHc.aestronglyMeasurable]
  have hint : Integrable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 (gaussianReal 0 w))) =>
      H (fieldAt[gaussianReal 0 w, θ, q, p.1, p.2.1,
        fun i => clipDensity (gaussianReal 0 w) (p.2.2 i)]))
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => μ))) :=
    Integrable.of_bound (hHc.measurable.comp hfield).aestronglyMeasurable 1 (ae_of_all _ hb)
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  set Φ₁ : (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 (gaussianReal 0 w)) →
      (Fin r → T) × (Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w)) :=
    fun p => (fun j => p.1 j, fun i => p.2 (i.1, i.2)) with hΦ₁
  have hΦ₁m : Measurable Φ₁ := by fun_prop
  have h1 : ((Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => μ)).map Φ₁ =
      (Measure.pi fun _ : Fin r => ν).prod (Measure.pi fun _ : Fin r × Fin q => μ) := by
    have e1 := Measure.map_infinitePi_comp_injective ν (f := fun j : Fin r => (j : ℕ))
      Fin.val_injective
    have e2 := Measure.map_infinitePi_comp_injective μ
      (f := fun i : Fin r × Fin q => ((i.1 : ℕ), (i.2 : ℕ)))
      (fun i i' h => by
        simp only [Prod.mk.injEq, Fin.val_inj] at h
        exact Prod.ext h.1 h.2)
    rw [← Measure.infinitePi_eq_pi (fun _ : Fin r => ν),
      ← Measure.infinitePi_eq_pi (fun _ : Fin r × Fin q => μ), ← e1, ← e2,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    rfl
  have hGm := measurable_prod_integral_mul_normalizedProductAverage (w := w) (r := r) (q := q)
    hθm hθ0 hf hfb
  have hGb : ∀ p : (Fin r → T) × (Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w)),
      ‖∏ s, ∫ ε, f s ε * normalizedProductAverage (gaussianReal 0 w)
        (fun σ ε => exp (∑ k, θ (p.1 k) (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)))
        (fun i => clipDensity (gaussianReal 0 w) (p.2 i)) ε ∂gaussianReal 0 w‖ ≤ 1 := fun p =>
    (Real.norm_eq_abs _).le.trans (abs_prod_integral_mul_normalizedProductAverage_le_one hθm hθ0
      hf hfb p.1 p.2)
  have h2 := integral_map (μ := (Measure.infinitePi fun _ : ℕ => ν).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => μ)) hΦ₁m.aemeasurable hGm.aestronglyMeasurable
  rw [h1, integral_prod _ (Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ hGb))] at h2
  exact h2.symm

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
      ∫ z : ({I : {I : Finset (ι N) // I.card = q + 1} // ¬ Disjoint I.1 {a N}} → ℕ × (ℕ → T)) ×
          ({J : Finset {j // j ∉ ({a N} : Finset (ι N))} // J.card = q + 1} → ℕ × (ℕ → T)),
        ∏ s, (∫ σ, f s (σ (a N)) * exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.1 {a N} then 0
              else (glueDisorder (q + 1) {a N} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a N} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a N} (fun J => (z.2 J).1)
            (fun J => (z.2 J).2)) /
          ∫ σ, exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.1 {a N} then 0
              else (glueDisorder (q + 1) {a N} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a N} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a N} (fun J => (z.2 J).1)
            (fun J => (z.2 J).2)
        ∂((Measure.pi fun _ : {I : {I : Finset (ι N) // I.card = q + 1} //
              ¬ Disjoint I.1 {a N}} =>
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
  -- the law of the cavity densities
  set μ : ℕ → Measure (Lp ℝ 1 (gaussianReal 0 w)) := fun N =>
    siteLaw[gaussianReal 0 w, θ, ν, lam N, (⟨b N, hb N⟩ : {j // j ∉ ({a N} : Finset (ι N))})]
    with hμ
  have hYm : ∀ N, Measurable fun ω : {I : Finset {j // j ∉ ({a N} : Finset (ι N))} //
      I.card = q + 1} → ℕ × (ℕ → T) => gibbsSiteDensity (q + 1) θ (gaussianReal 0 w)
        (fun I => (ω I).1) (fun I => (ω I).2) ⟨b N, hb N⟩ := fun N =>
    (measurable_pi_apply _).comp
      (measurable_gibbsSiteDensity (Sθ := fun _ => 0) (gaussianReal 0 w) hθjoint hθ0)
  have hμP : ∀ N, IsProbabilityMeasure (μ N) := fun N =>
    (Measure.isProbabilityMeasure_map_iff (hYm N).aemeasurable).2 inferInstance
  have hμ1 : ∀ N, μ N {f | 0 ≤ᵐ[gaussianReal 0 w] f ∧ ∫ x, f x ∂gaussianReal 0 w = 1} = 1 :=
    fun N => by
      rw [hμ, Measure.map_apply (hYm N)
        (isClosed_setOf_ae_nonneg_integral_eq_one (gaussianReal 0 w)).measurableSet]
      have : (fun ω : {I : Finset {j // j ∉ ({a N} : Finset (ι N))} // I.card = q + 1} →
          ℕ × (ℕ → T) => gibbsSiteDensity (q + 1) θ (gaussianReal 0 w)
            (fun I => (ω I).1) (fun I => (ω I).2) ⟨b N, hb N⟩) ⁻¹'
          {f | 0 ≤ᵐ[gaussianReal 0 w] f ∧ ∫ x, f x ∂gaussianReal 0 w = 1} = Set.univ :=
        Set.eq_univ_of_forall fun ω => gibbsSiteDensity_mem (Sθ := fun _ => 0)
          (gaussianReal 0 w) _ _ (fun t => hθjoint.comp measurable_prodMk_left) hθ0 _
      rw [this, measure_univ]
  -- the common integrand over the number of terms
  set Φ : ℕ → ℕ → ℝ := fun N r => ∫ u : Fin r → T,
    ∫ X : Fin r × Fin q → Lp ℝ 1 (gaussianReal 0 w),
      ∏ s, ∫ ε, f s ε * normalizedProductAverage (gaussianReal 0 w)
        (fun σ ε => exp (∑ k, θ (u k) (Fin.snoc (α := fun _ => ℝ) (fun l => σ (k, l)) ε)))
        (fun i => clipDensity (gaussianReal 0 w) (X i)) ε ∂gaussianReal 0 w
      ∂Measure.pi (fun _ => μ N) ∂Measure.pi (fun _ => ν) with hΦ
  have hΦb : ∀ N r, |Φ N r| ≤ 1 := fun N r => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun u => ?_)).trans
      (by simp)
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun X => ?_)).trans
      (by simp)
    exact (Real.norm_eq_abs _).le.trans
      (abs_prod_integral_mul_normalizedProductAverage_le_one hθjoint hθ0 hfm hfb u X)
  have hD : ∀ N, ∫ r, ∫ u : Fin r → T,
      decoupledAt (q + 1) θ w
        (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N))
        (fun j y => ∫ ε, (fun j (_ : ℝ) ε => Option.elim j 1 (fun s => f s ε)) j (y none) ε *
          exp (∑ k, θ (u k) (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε))
            ∂gaussianReal 0 w)
        (fun y => ∏ s, y (some s) / y none) (fun _ => ⟨b N, hb N⟩)
      ∂Measure.pi (fun _ : Fin r => ν)
      ∂poissonMeasure (Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} //
        ¬ Disjoint I.1 {a N}} * lam N) =
      ∫ r, Φ N r ∂poissonMeasure (lam N * ((Fintype.card (ι N) - 1).choose q : ℝ≥0)) := fun N => by
    have hc : Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} // ¬ Disjoint I.1 {a N}} =
        (Fintype.card (ι N) - 1).choose q := by
      convert card_clause_not_disjoint_singleton (ι := ι N) q (a N)
    rw [hc, mul_comm]
    refine integral_congr_ae (ae_of_all _ fun r => integral_congr_ae (ae_of_all _ fun u => ?_))
    exact decoupledAt_cloud_eq_integral_fieldAt hθjoint hθ0 ν (lam N) hfm hfb u _
  have hT : ∀ N, ∫ Y, ∏ s, ∫ ε, f s ε * Y ε ∂gaussianReal 0 w
      ∂continuousSpinOperator (gaussianReal 0 w) θ ν γ (μ N) =
      ∫ r, Φ N r ∂poissonMeasure γ := fun N =>
    integral_continuousSpinOperator_prod_eq hθjoint hθ0 ν γ (μ N) (hμ1 N) hfm hfb
  have hDT : Tendsto (fun N =>
      ∫ r, Φ N r ∂poissonMeasure (lam N * ((Fintype.card (ι N) - 1).choose q : ℝ≥0)) -
        ∫ r, Φ N r ∂poissonMeasure γ) atTop (𝓝 0) := by
    have hr : Tendsto (fun N => 2 * 1 *
        |((lam N * ((Fintype.card (ι N) - 1).choose q : ℝ≥0) : ℝ≥0) : ℝ) - γ|) atTop (𝓝 0) := by
      have := ((NNReal.tendsto_coe.2 hrate).sub_const (γ : ℝ)).abs.const_mul (2 * 1)
      simpa using this
    refine squeeze_zero_norm (fun N => ?_) hr
    rw [Real.norm_eq_abs]
    exact abs_integral_poissonMeasure_sub_le _ (hΦb N) _ _
  have h2 := h.add hDT
  simp only [hD, ← hT, sub_add_sub_cancel, Option.elim_some, Option.elim_none, one_mul,
    add_zero] at h2
  exact h2

end Moments

end SpinGlasses
