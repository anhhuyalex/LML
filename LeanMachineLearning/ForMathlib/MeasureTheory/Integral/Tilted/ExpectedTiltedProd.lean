/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ExpectedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.Absorption

import TauCeti.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# A tilted product with an independent perturbation coordinate

Model-free core of the decoupled endpoint (5.59)--(5.62) in Talagrand's proof of Theorem 5.4.3.
A base space `X × Ξ` carries the product `μ.prod ν`; the energy `E ω x` of the environment `ω`
depends on `x` only. The environment is `(ω, z) ∈ Ω × Z`. Two perturbations are compared:
`γ z ξ` (which decouples `ξ` from `x`) and `W (ω, z) (x, ξ)`. The observable is
`h z ξ * f ω x` and the tilt is the product of an `x`-part and a `ξ`-part.

* `integral_integral_tilted_prod_mul_eq_zero`: under the decoupled tilt `E + γ` the average
  of `h z ξ * f ω x` factors; if the `ξ`-factor averages to zero (the fixed-point equation (5.46))
  the whole average vanishes (`ψ_*(0) = 0`);
* `integral_integral_tilted_prod_le_of_forall_le`: a bound for the average at all fixed `(z, ξ)`
  is a bound for the average under the product tilt;
* `integral_integral_tilted_prod_sq_mul_le`, `integral_integral_tilted_prod_sub_sq_le`: the two
  second moments under the tilt of `E` alone, by Fubini and independence of the coordinate;
* `abs_integral_integral_tilted_prod_mul_le`: the resulting bound (5.62) for the average under
  `E + W`, from `abs_integral_integral_tilted_add_sub_le_weighted`;
* `abs_integral_integral_tilted_prod_mul_le_of_le_one`: its case `l = 1 / p`, if the four functions
  are bounded by multiples of one number `p ≤ 1`;
* `integral_integral_tilted_prod_eq_integral_tilted_prod_tilted`: the tilt by `E + W` in two
  stages, first by `E`, then by `W`;
* `integral_integral_tilted_sq_le_of_centered_prod`: second-moment bound after comparing
  the full and deleted laws and absorbing the supremum over the observable family.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω Z X Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ξ]

/-- **A uniform bound at fixed perturbation coordinates.** Let the tilt depend on the first
coordinate only. If the average of a bounded `g (ω, z) (x, ξ)` over `ω` and over `x`, under the tilt
of `E`, is at most `S` for all fixed `z` and `ξ`, then so is its average over the product tilt and
over `(ω, z)`, by Fubini's theorem and the independence of `ξ` from `(ω, x)`. -/
theorem integral_integral_tilted_prod_le_of_forall_le
    {μ : Measure X} [SFinite μ] {ν : Measure Ξ} [IsProbabilityMeasure ν] {P : Measure Ω}
    [IsFiniteMeasure P] {ρ : Measure Z} [IsProbabilityMeasure ρ] {E : Ω → X → ℝ}
    {g : Ω × Z → X × Ξ → ℝ} (hE : Measurable fun p : Ω × X => E p.1 p.2)
    (hg : Measurable fun p : (Ω × Z) × (X × Ξ) => g p.1 p.2) {C : ℝ} (hgb : ∀ p a, |g p a| ≤ C)
    {S : ℝ} (hS : ∀ z ξ, ∫ ω, ∫ x, g (ω, z) (x, ξ) ∂μ.tilted (E ω) ∂P ≤ S) :
    ∫ p : Ω × Z, ∫ a : X × Ξ, g p a ∂(μ.prod ν).tilted (fun a => E p.1 a.1) ∂P.prod ρ ≤ S := by
  rcases isEmpty_or_nonempty (Ω × Z) with _ | ⟨⟨p₀⟩⟩
  · obtain ⟨z⟩ := ρ.nonempty_of_neZero
    obtain ⟨ξ⟩ := ν.nonempty_of_neZero
    have : IsEmpty Ω := ⟨fun ω => isEmptyElim (ω, z)⟩
    simpa only [integral_of_isEmpty, integral_zero] using hS z ξ
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · obtain ⟨ξ⟩ := ν.nonempty_of_neZero
    simpa only [integral_of_isEmpty, integral_zero] using hS p₀.2 ξ
  obtain ⟨ξ₀⟩ := ν.nonempty_of_neZero
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgb p₀ (x₀, ξ₀))
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Ω × (Z × Ξ) → ℝ, ∀ r, Ψ r =
      ∫ x, g (r.1, r.2.1) (x, r.2.2) ∂μ.tilted (E r.1) := ⟨_, fun _ => rfl⟩
  have hΨm : Measurable Ψ := by
    rw [funext hΨ]
    exact measurable_integral_tilted_dep (μ := μ) (e := fun (r : Ω × (Z × Ξ)) x => E r.1 x)
      (Y := fun (r : Ω × (Z × Ξ)) x => g (r.1, r.2.1) (x, r.2.2))
      (hE.comp (f := fun p : (Ω × (Z × Ξ)) × X => (p.1.1, p.2)) (by fun_prop))
      (hg.comp (f := fun p : (Ω × (Z × Ξ)) × X => ((p.1.1, p.1.2.1), (p.2, p.1.2.2)))
        (by fun_prop))
  have hΨb (r) : |Ψ r| ≤ C := by
    rw [hΨ]; exact abs_integral_tilted_le_of_forall_abs_le hC fun x => hgb _ _
  -- the inner integral over the product is an iterated integral
  have hin (p : Ω × Z) : ∫ a : X × Ξ, g p a ∂(μ.prod ν).tilted (fun a => E p.1 a.1) =
      ∫ ξ, Ψ (p.1, (p.2, ξ)) ∂ν := by
    have hgi : Integrable (g p) ((μ.tilted (E p.1)).prod ν) := integrable_of_measurable_bound
      (hg.comp (f := fun a : X × Ξ => (p, a)) (by fun_prop)) (hgb p)
    rw [tilted_prod_comp_fst μ ν (E p.1), integral_prod_symm _ hgi]
    exact integral_congr_ae (ae_of_all _ fun ξ => (hΨ (p.1, (p.2, ξ))).symm)
  have hint : Integrable Ψ (P.prod (ρ.prod ν)) := integrable_of_measurable_bound hΨm hΨb
  have hmp := measurePreserving_prodAssoc P ρ ν
  have e1 : ∫ q : (Ω × Z) × Ξ, Ψ (q.1.1, (q.1.2, q.2)) ∂((P.prod ρ).prod ν) =
      ∫ y, Ψ y ∂(P.prod (ρ.prod ν)) := hmp.integral_comp' (g := Ψ)
  simp_rw [hin]
  rw [← integral_prod (f := fun q : (Ω × Z) × Ξ => Ψ (q.1.1, (q.1.2, q.2)))
    (hmp.integrable_comp_of_integrable hint), e1, integral_prod_symm _ hint]
  refine (integral_mono hint.integral_prod_right (integrable_const S) fun s => ?_).trans_eq
    (by simp)
  simpa only [hΨ] using hS s.1 s.2

/-- **The first second moment of (5.62).** Under the tilt of the product by `E` alone (which does
not see `ξ`), the second moment of `h z ξ * f ω x` is at most `H ²` times the second moment of
`f` under the tilt of `E`, when `|h| ≤ H`. -/
theorem integral_integral_tilted_prod_sq_mul_le
    {μ : Measure X} [SFinite μ] {ν : Measure Ξ} [IsProbabilityMeasure ν] {P : Measure Ω}
    [IsFiniteMeasure P] {ρ : Measure Z} [IsProbabilityMeasure ρ] {E f : Ω → X → ℝ}
    {h : Z → Ξ → ℝ} (hE : Measurable fun p : Ω × X => E p.1 p.2)
    (hf : Measurable fun p : Ω × X => f p.1 p.2) (hh : Measurable fun p : Z × Ξ => h p.1 p.2)
    {F H : ℝ} (hfb : ∀ ω x, |f ω x| ≤ F) (hhb : ∀ z ξ, |h z ξ| ≤ H) :
    ∫ p : Ω × Z, ∫ a : X × Ξ, (h p.2 a.2 * f p.1 a.1) ^ 2
      ∂(μ.prod ν).tilted (fun a => E p.1 a.1) ∂P.prod ρ ≤
      H ^ 2 * ∫ ω, ∫ x, f ω x ^ 2 ∂μ.tilted (E ω) ∂P := by
  refine integral_integral_tilted_prod_le_of_forall_le hE
    (g := fun p a => (h p.2 a.2 * f p.1 a.1) ^ 2) (C := (H * F) ^ 2)
    (((hh.comp (f := fun q : (Ω × Z) × (X × Ξ) => (q.1.2, q.2.2)) (by fun_prop)).mul
      (hf.comp (f := fun q : (Ω × Z) × (X × Ξ) => (q.1.1, q.2.1)) (by fun_prop))).pow_const 2)
    (fun p a => ?_) fun z ξ => ?_
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_mul_le_mul_of_abs_le (hhb _ _) (hfb _ _)) 2
  · simp_rw [mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.2 ((hhb z ξ).trans (le_abs_self H)))
      (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)

/-- **The second second moment of (5.62).** If `∫ ω, ∫ x, (W (ω, z) (x, ξ) - γ z ξ) ^ 2 ≤ Sb`
under the tilt of `E`, for every fixed `(z, ξ)`, then the same bound holds for the average over the
product tilt and over `z`, by Fubini and independence of `ξ` from `(ω, x)`. -/
theorem integral_integral_tilted_prod_sub_sq_le
    {μ : Measure X} [SFinite μ] {ν : Measure Ξ} [IsProbabilityMeasure ν] {P : Measure Ω}
    [IsFiniteMeasure P] {ρ : Measure Z} [IsProbabilityMeasure ρ] {E : Ω → X → ℝ}
    {γ : Z → Ξ → ℝ} {W : Ω × Z → X × Ξ → ℝ} (hE : Measurable fun p : Ω × X => E p.1 p.2)
    (hγ : Measurable fun p : Z × Ξ => γ p.1 p.2)
    (hW : Measurable fun p : (Ω × Z) × (X × Ξ) => W p.1 p.2)
    {w : ℝ} (hγb : ∀ z ξ, |γ z ξ| ≤ w) (hWb : ∀ p a, |W p a| ≤ w) {Sb : ℝ}
    (hSb : ∀ z ξ, ∫ ω, ∫ x, (W (ω, z) (x, ξ) - γ z ξ) ^ 2 ∂μ.tilted (E ω) ∂P ≤ Sb) :
    ∫ p : Ω × Z, ∫ a : X × Ξ, (W p a - γ p.2 a.2) ^ 2
      ∂(μ.prod ν).tilted (fun a => E p.1 a.1) ∂P.prod ρ ≤ Sb :=
  integral_integral_tilted_prod_le_of_forall_le hE
    (g := fun p a => (W p a - γ p.2 a.2) ^ 2) (C := (w + w) ^ 2)
    ((hW.sub (hγ.comp (f := fun q : (Ω × Z) × (X × Ξ) => (q.1.2, q.2.2)) (by fun_prop))).pow_const
      2)
    (fun p a => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_add_of_abs_le (hWb p a) (hγb _ _)) 2) hSb

/-- **`ψ_*(0) = 0` in (5.60).** Under the decoupled tilt `E ω x + γ z ξ` the average of
`h z ξ * f ω x` is the product of an `(ω, x)`-average and the `(z, ξ)`-average of `h`, which
vanishes when the fixed-point equation holds. No measurability or integrability is needed. -/
theorem integral_integral_tilted_prod_mul_eq_zero
    {μ : Measure X} [SFinite μ] {ν : Measure Ξ} [SFinite ν] {P : Measure Ω} [SFinite P]
    {ρ : Measure Z} [SFinite ρ] {E f : Ω → X → ℝ} {h γ : Z → Ξ → ℝ}
    (hfix : ∫ z, ∫ ξ, h z ξ ∂ν.tilted (γ z) ∂ρ = 0) :
    ∫ p : Ω × Z, ∫ a : X × Ξ, h p.2 a.2 * f p.1 a.1
      ∂(μ.prod ν).tilted (fun a => E p.1 a.1 + γ p.2 a.2) ∂P.prod ρ = 0 := by
  have h1 : ∀ p : Ω × Z, ∫ a : X × Ξ, h p.2 a.2 * f p.1 a.1
      ∂(μ.prod ν).tilted (fun a => E p.1 a.1 + γ p.2 a.2) =
      (∫ x, f p.1 x ∂μ.tilted (E p.1)) * ∫ ξ, h p.2 ξ ∂ν.tilted (γ p.2) := fun p => by
    rw [← Measure.prod_tilted]
    simp_rw [mul_comm (h _ _)]
    exact integral_prod_mul (μ := μ.tilted (E p.1)) (ν := ν.tilted (γ p.2))
      (fun x => f p.1 x) (fun ξ => h p.2 ξ)
  simp_rw [h1]
  rw [integral_prod_mul (μ := P) (ν := ρ) (fun ω => ∫ x, f ω x ∂μ.tilted (E ω))
    (fun z => ∫ ξ, h z ξ ∂ν.tilted (γ z)), hfix, mul_zero]


/-- **Two-stage form of a product tilt.** The Gibbs law of `E ω x + W (ω, z) (x, ξ)` for the
base `μ ⊗ ν` is the Gibbs law of the field `W` for the base `(μ tilted by E ω) ⊗ ν`; the quenched
average over `(ω, z)` is an iterated integral. -/
theorem integral_integral_tilted_prod_eq_integral_tilted_prod_tilted {μ : Measure X}
    [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν] {P : Measure Ω}
    [IsFiniteMeasure P] {ρ : Measure Z} [IsFiniteMeasure ρ] {E : Ω → X → ℝ}
    {W g : Ω × Z → X × Ξ → ℝ} (hE : Measurable fun p : Ω × X => E p.1 p.2)
    (hW : Measurable fun p : (Ω × Z) × (X × Ξ) => W p.1 p.2)
    (hg : Measurable fun p : (Ω × Z) × (X × Ξ) => g p.1 p.2) {S T C : ℝ}
    (hES : ∀ ω x, E ω x ≤ S) (hWT : ∀ p a, W p a ≤ T) (hgC : ∀ p a, |g p a| ≤ C) :
    ∫ p, ∫ a, g p a ∂((μ.prod ν).tilted fun a => E p.1 a.1 + W p a) ∂(P.prod ρ) =
      ∫ ω, ∫ z, ∫ a, g (ω, z) a ∂(((μ.tilted (E ω)).prod ν).tilted (W (ω, z))) ∂ρ ∂P := by
  have hEW : Measurable fun p : (Ω × Z) × (X × Ξ) => E p.1.1 p.2.1 + W p.1 p.2 :=
    (hE.comp (f := fun p : (Ω × Z) × (X × Ξ) => (p.1.1, p.2.1)) (by fun_prop)).add hW
  have hprob (p : Ω × Z) : IsProbabilityMeasure
      ((μ.prod ν).tilted fun a => E p.1 a.1 + W p a) :=
    isProbabilityMeasure_tilted_of_ae_le (hEW.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun a => add_le_add (hES _ _) (hWT _ _))
  rw [integral_prod _ (Integrable.of_bound (measurable_integral_tilted_dep hEW
    hg).aestronglyMeasurable C (ae_of_all _ fun p => abs_integral_le_of_forall_abs_le _ (hgC p)))]
  refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun z => ?_))
  dsimp only
  rw [← tilted_prod_comp_fst μ ν (E ω), tilted_tilted (f := fun a : X × Ξ => E ω a.1)
    (integrable_exp_of_ae_le ((hE.comp measurable_prodMk_left).comp measurable_fst).aemeasurable
    (ae_of_all _ fun a => hES ω a.1))]
  rfl

/-- **The linear tilt of (5.59)--(5.62), model free.** Let `|f| ≤ F`, `|h| ≤ H`, `|γ|, |W| ≤ w`,
assume the fixed-point equation `∫ z, ∫ ξ, h z ξ ∂ν.tilted (γ z) ∂ρ = 0` and
`∫ ω, ∫ x, (W - γ)² ∂μ.tilted (E ω) ∂P ≤ Sb` at every `(z, ξ)`. Then for every `l > 0` the
average of `h z ξ * f ω x` under the product tilt of `E ω x + W (ω, z) (x, ξ)` is at most
`e^{2w} (l H² 𝔼⟨f²⟩ + l⁻¹ Sb) / 2`, where `𝔼⟨f²⟩` is the second moment under the tilt of `E`. -/
theorem abs_integral_integral_tilted_prod_mul_le
    {μ : Measure X} [SFinite μ] {ν : Measure Ξ} [IsProbabilityMeasure ν] {P : Measure Ω}
    [IsFiniteMeasure P] {ρ : Measure Z} [IsProbabilityMeasure ρ] {E f : Ω → X → ℝ}
    {h γ : Z → Ξ → ℝ} {W : Ω × Z → X × Ξ → ℝ} (hE : Measurable fun p : Ω × X => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω)))
    (hf : Measurable fun p : Ω × X => f p.1 p.2) (hh : Measurable fun p : Z × Ξ => h p.1 p.2)
    (hγ : Measurable fun p : Z × Ξ => γ p.1 p.2)
    (hW : Measurable fun p : (Ω × Z) × (X × Ξ) => W p.1 p.2) {w F H : ℝ}
    (hfb : ∀ ω x, |f ω x| ≤ F) (hhb : ∀ z ξ, |h z ξ| ≤ H) (hγb : ∀ z ξ, |γ z ξ| ≤ w)
    (hWb : ∀ p a, |W p a| ≤ w) (hfix : ∫ z, ∫ ξ, h z ξ ∂ν.tilted (γ z) ∂ρ = 0) {Sb : ℝ}
    (hSb : ∀ z ξ, ∫ ω, ∫ x, (W (ω, z) (x, ξ) - γ z ξ) ^ 2 ∂μ.tilted (E ω) ∂P ≤ Sb)
    {l : ℝ} (hl : 0 < l) :
    |∫ p : Ω × Z, ∫ a : X × Ξ, h p.2 a.2 * f p.1 a.1
        ∂(μ.prod ν).tilted (fun a => E p.1 a.1 + W p a) ∂P.prod ρ| ≤
      Real.exp (2 * w) * ((l * (H ^ 2 * ∫ ω, ∫ x, f ω x ^ 2 ∂μ.tilted (E ω) ∂P) +
        l⁻¹ * Sb) / 2) := by
  have hprob' : ∀ p : Ω × Z, IsProbabilityMeasure ((μ.prod ν).tilted fun a => E p.1 a.1) :=
    fun p => by
      rw [tilted_prod_comp_fst μ ν (E p.1)]
      infer_instance
  have hE' : Measurable fun q : (Ω × Z) × (X × Ξ) => E q.1.1 q.2.1 :=
    hE.comp (f := fun q : (Ω × Z) × (X × Ξ) => (q.1.1, q.2.1)) (by fun_prop)
  have hγ' : Measurable fun q : (Ω × Z) × (X × Ξ) => γ q.1.2 q.2.2 :=
    hγ.comp (f := fun q : (Ω × Z) × (X × Ξ) => (q.1.2, q.2.2)) (by fun_prop)
  have hg : Measurable fun q : (Ω × Z) × (X × Ξ) => h q.1.2 q.2.2 * f q.1.1 q.2.1 :=
    (hh.comp (f := fun q : (Ω × Z) × (X × Ξ) => (q.1.2, q.2.2)) (by fun_prop)).mul
      (hf.comp (f := fun q : (Ω × Z) × (X × Ξ) => (q.1.1, q.2.1)) (by fun_prop))
  have hmain := abs_integral_integral_tilted_add_sub_le_weighted (μ := μ.prod ν)
    (P := P.prod ρ) (E := fun p a => E p.1 a.1) (W₀ := fun p a => γ p.2 a.2) (W₁ := W)
    (g := fun p a => h p.2 a.2 * f p.1 a.1) (w := w) (G := H * F) hE' hprob' hγ' hW hg
    (fun p a => hγb _ _) hWb
    (fun p a =>
      abs_mul_le_mul_of_abs_le (hhb _ _) (hfb _ _))
    hl
  have h0 := integral_integral_tilted_prod_mul_eq_zero (μ := μ) (ν := ν) (P := P) (ρ := ρ)
    (E := E) (f := f) (h := h) (γ := γ) hfix
  have h2 := integral_integral_tilted_prod_sq_mul_le (μ := μ) (ν := ν) (P := P) (ρ := ρ)
    hE hf hh hfb hhb
  have h3 := integral_integral_tilted_prod_sub_sq_le (μ := μ) (ν := ν) (P := P) (ρ := ρ)
    hE hγ hW hγb hWb hSb
  rw [h0, sub_zero] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have := mul_le_mul_of_nonneg_left h2 hl.le
  have := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hl.le)
  linarith

/-- **The linear tilt at `l = 1 / p`.** The case of `abs_integral_integral_tilted_prod_mul_le` in
which the four functions are controlled by one small number `p ≤ 1`: if `|f|, |h| ≤ 2 p` and
`|γ|, |W| ≤ p`, the average of `h z ξ * f ω x` under the product tilt of `E ω x + W (ω, z) (x, ξ)`
is at most `2 e² p (𝔼⟨f²⟩ + Sb)`. The case `p = 0` is included. -/
theorem abs_integral_integral_tilted_prod_mul_le_of_le_one
    {μ : Measure X} [SFinite μ] {ν : Measure Ξ} [IsProbabilityMeasure ν] {P : Measure Ω}
    [IsFiniteMeasure P] {ρ : Measure Z} [IsProbabilityMeasure ρ] {E f : Ω → X → ℝ}
    {h γ : Z → Ξ → ℝ} {W : Ω × Z → X × Ξ → ℝ} (hE : Measurable fun p : Ω × X => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω)))
    (hf : Measurable fun p : Ω × X => f p.1 p.2) (hh : Measurable fun p : Z × Ξ => h p.1 p.2)
    (hγ : Measurable fun p : Z × Ξ => γ p.1 p.2)
    (hW : Measurable fun p : (Ω × Z) × (X × Ξ) => W p.1 p.2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hfb : ∀ ω x, |f ω x| ≤ 2 * p) (hhb : ∀ z ξ, |h z ξ| ≤ 2 * p) (hγb : ∀ z ξ, |γ z ξ| ≤ p)
    (hWb : ∀ r a, |W r a| ≤ p) (hfix : ∫ z, ∫ ξ, h z ξ ∂ν.tilted (γ z) ∂ρ = 0) {Sb : ℝ}
    (hSb : ∀ z ξ, ∫ ω, ∫ x, (W (ω, z) (x, ξ) - γ z ξ) ^ 2 ∂μ.tilted (E ω) ∂P ≤ Sb) :
    |∫ r : Ω × Z, ∫ a : X × Ξ, h r.2 a.2 * f r.1 a.1
        ∂(μ.prod ν).tilted (fun a => E r.1 a.1 + W r a) ∂P.prod ρ| ≤
      2 * Real.exp 2 * p * ((∫ ω, ∫ x, f ω x ^ 2 ∂μ.tilted (E ω) ∂P) + Sb) := by
  obtain rfl | hp := hp0.eq_or_lt
  · have hh0 : ∀ z ξ, h z ξ = 0 := fun z ξ => abs_nonpos_iff.1 ((hhb z ξ).trans (by simp))
    simp [hh0]
  have key := abs_integral_integral_tilted_prod_mul_le hE hprob hf hh hγ hW hfb hhb hγb hWb hfix
    hSb (inv_pos.2 hp)
  obtain ⟨z⟩ := ρ.nonempty_of_neZero
  obtain ⟨ξ⟩ := ν.nonempty_of_neZero
  have hS0 : 0 ≤ Sb := (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _).trans
    (hSb z ξ)
  have hA0 : 0 ≤ ∫ ω, ∫ x, f ω x ^ 2 ∂μ.tilted (E ω) ∂P :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  revert key hA0
  generalize ∫ ω, ∫ x, f ω x ^ 2 ∂μ.tilted (E ω) ∂P = A
  intro key hA0
  refine key.trans ?_
  have e : (p⁻¹ * ((2 * p) ^ 2 * A) + p⁻¹⁻¹ * Sb) / 2 = p * (2 * A + Sb / 2) := by
    field_simp
  have h : p * (2 * A + Sb / 2) ≤ 2 * (p * (A + Sb)) := by
    linarith only [mul_nonneg hp.le hS0]
  rw [e]
  calc _ ≤ Real.exp 2 * (2 * (p * (A + Sb))) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith only [hp1])) h (by positivity)
          (Real.exp_pos _).le
    _ = _ := by ring

/-- Removing the perturbation `W` and replacing the observable `A` by an observable `F` of the first
coordinates within `d` changes a second moment by the factor `exp (2 w)` and the term `4 w d`. -/
private theorem integral_integral_tilted_sq_le_exp_mul_add {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure X} [IsProbabilityMeasure μ] {ρ : Measure Z} [IsProbabilityMeasure ρ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {E₀ F : Ω → X → ℝ} {W A : Ω × Z → X × Ξ → ℝ}
    (he₀ : Measurable (Function.uncurry E₀)) (hW : Measurable (Function.uncurry W))
    (hF : Measurable (Function.uncurry F)) (hA : Measurable (Function.uncurry A)) {w d : ℝ}
    {Ebound : Ω → ℝ} (hE₀b : ∀ ω a, E₀ ω a ≤ Ebound ω) (hWb : ∀ p t, |W p t| ≤ w)
    (hFb : ∀ ω a, |F ω a| ≤ 2 * w) (hAb : ∀ p t, |A p t| ≤ 2 * w)
    (hdiff : ∀ (p : Ω × Z) (t : X × Ξ), |F p.1 t.1 - A p t| ≤ d) :
    ∫ ω, ∫ x, F ω x ^ 2 ∂μ.tilted (E₀ ω) ∂P ≤ Real.exp (2 * w) *
      ((∫ p, ∫ t, A p t ^ 2 ∂(μ.prod ν).tilted (fun t => E₀ p.1 t.1 + W p t) ∂P.prod ρ) +
        4 * w * d) := by
  have hp : Measurable (fun p : (Ω × Z) × (X × Ξ) => (p.1.1, p.2.1)) := by fun_prop
  have hEm : Measurable (Function.uncurry fun (p : Ω × Z) (t : X × Ξ) => E₀ p.1 t.1 + W p t) :=
    (he₀.comp hp).add hW
  have hEb (p : Ω × Z) (t : X × Ξ) : E₀ p.1 t.1 + W p t ≤ Ebound p.1 + w :=
    add_le_add (hE₀b p.1 t.1) (le_of_abs_le (hWb p t))
  have hprob (p : Ω × Z) :
      IsProbabilityMeasure ((μ.prod ν).tilted fun t => E₀ p.1 t.1 + W p t) :=
    isProbabilityMeasure_tilted_of_ae_le (hEm.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ (hEb p))
  have h₁ := integral_integral_tilted_le_exp_mul_of_abs_sub_le (μ := μ.prod ν)
    (P := P.prod ρ) (E₀ := fun p t => E₀ p.1 t.1 + W p t) (E₁ := fun p t => E₀ p.1 t.1)
    hEm (he₀.comp hp) (B := fun p => Ebound p.1 + w) hEb
    (C := w) (fun p t => by simpa only [sub_add_cancel_left, abs_neg] using hWb p t)
    (G := fun p t => F p.1 t.1 ^ 2) ((hF.comp hp).pow_const 2) (fun _ _ => sq_nonneg _)
    fun p t => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hFb p.1 t.1) 2
  have hfirst : ∫ p : Ω × Z, ∫ t : X × Ξ, F p.1 t.1 ^ 2
      ∂(μ.prod ν).tilted (fun t => E₀ p.1 t.1) ∂P.prod ρ =
        ∫ ω, ∫ x, F ω x ^ 2 ∂μ.tilted (E₀ ω) ∂P := by
    have hin (p : Ω × Z) : ∫ t : X × Ξ, F p.1 t.1 ^ 2 ∂(μ.prod ν).tilted (fun t => E₀ p.1 t.1) =
        ∫ a, F p.1 a ^ 2 ∂μ.tilted (E₀ p.1) := by
      have := isProbabilityMeasure_tilted_of_ae_le (μ := μ)
        (he₀.comp (measurable_prodMk_left (x := p.1))).aemeasurable (ae_of_all _ (hE₀b p.1))
      rw [tilted_prod_comp_fst]
      exact integral_prod_fun_fst_of_isProbabilityMeasure _ ν fun a => F p.1 a ^ 2
    simp_rw [hin]
    exact integral_prod_fun_fst_of_isProbabilityMeasure P ρ
      fun ω => ∫ a, F ω a ^ 2 ∂μ.tilted (E₀ ω)
  have h₂ := integral_integral_tilted_sq_le_add_of_abs_sub_le hEm hprob (P := P.prod ρ)
    (hF.comp hp) hA (fun p t => hFb p.1 t.1) hAb hdiff
  rw [hfirst] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans_eq (by ring)) (Real.exp_nonneg _))

/-- The arithmetic of one step of `integral_integral_tilted_sq_le_of_centered_prod`. -/
private theorem le_half_mul_add_of_abs_le {w d S a b I : ℝ} (hw : 0 < w) (hd : 0 ≤ d)
    (hS : 0 ≤ S) (hsmall : 4 * Real.exp 4 * w ≤ 1)
    (hb : b ≤ Real.exp (2 * w) * (S + 4 * w * d))
    (hI : |I| ≤ Real.exp (2 * w) * (((2 * w)⁻¹ * ((2 * w) ^ 2 * b) +
      (2 * w)⁻¹⁻¹ * (Real.exp (2 * w) * (S + 4 * w * d))) / 2))
    (ha : a ≤ I + 2 * w * d) : a ≤ 1 / 2 * S + 4 * d := by
  have hw1 : w ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right (Real.one_le_exp (x := 4) (by norm_num)) hw.le]
  have hT : 0 ≤ S + 4 * w * d := by positivity
  have he : Real.exp (2 * w) * Real.exp (2 * w) ≤ Real.exp 4 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hI' : I ≤ 1 / 2 * (S + 4 * w * d) :=
    calc I ≤ Real.exp (2 * w) * (w * b + w * (Real.exp (2 * w) * (S + 4 * w * d))) :=
          (le_of_abs_le hI).trans_eq (by field_simp)
      _ ≤ Real.exp (2 * w) * (w * (Real.exp (2 * w) * (S + 4 * w * d)) +
            w * (Real.exp (2 * w) * (S + 4 * w * d))) := by gcongr
      _ = 2 * w * (S + 4 * w * d) * (Real.exp (2 * w) * Real.exp (2 * w)) := by ring
      _ ≤ 2 * w * (S + 4 * w * d) * Real.exp 4 := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 1 / 2 * (4 * Real.exp 4 * w) * (S + 4 * w * d) := by ring
      _ ≤ 1 / 2 * 1 * (S + 4 * w * d) := by gcongr
      _ = _ := by ring
  linarith [mul_le_mul_of_nonneg_right hw1 hd]

/-- Close the second-moment bound for a family of observables after separating one independent
coordinate. The centered term couples the deleted observable to the fresh coordinate. -/
theorem integral_integral_tilted_sq_le_of_centered_prod
    {Ω X Z Ξ T : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure X}
    [IsProbabilityMeasure μ] {ρ : Measure Z} [IsProbabilityMeasure ρ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {E₀ : Ω → X → ℝ} {W : Ω × Z → X × Ξ → ℝ}
    {G : T → Z → Ξ → ℝ} {B : Z → Ξ → ℝ} {F : T → Ω → X → ℝ}
    {A : T → Ω × Z → X × Ξ → ℝ} (he₀ : Measurable (Function.uncurry E₀))
    (hW : Measurable (Function.uncurry W)) (hBm : Measurable (Function.uncurry B))
    (hFm : ∀ x, Measurable (Function.uncurry (F x)))
    (hAm : ∀ x, Measurable (Function.uncurry (A x)))
    (hGm : ∀ x, Measurable (Function.uncurry (G x)))
    {w d : ℝ} (hw : 0 < w) (hd : 0 ≤ d) (hsmall : 4 * Real.exp 4 * w ≤ 1)
    {Ebound : Ω → ℝ} (hE₀b : ∀ ω a, E₀ ω a ≤ Ebound ω)
    (hWb : ∀ p t, |W p t| ≤ w) (hBb : ∀ z ξ, |B z ξ| ≤ w)
    (hFb : ∀ x ω a, |F x ω a| ≤ 2 * w) (hAb : ∀ x p t, |A x p t| ≤ 2 * w)
    (hGb : ∀ x z ξ, |G x z ξ| ≤ 2 * w)
    (hdiff : ∀ x (p : Ω × Z) (t : X × Ξ), |F x p.1 t.1 - A x p t| ≤ d)
    (hcenter : ∀ x, ∫ z, ∫ ξ, G x z ξ ∂ν.tilted (B z) ∂ρ = 0)
    (field : Z → Ξ → T)
    (hfield : ∀ ω z a ξ, W (ω, z) (a, ξ) - B z ξ = F (field z ξ) ω a)
    (y : T)
    (hcav : ∀ x, ∫ p, ∫ t, A x p t ^ 2 ∂(μ.prod ν).tilted (fun t => E₀ p.1 t.1 + W p t) ∂P.prod ρ ≤
      (∫ p, ∫ t, G x p.2 t.2 * F x p.1 t.1
        ∂(μ.prod ν).tilted (fun t => E₀ p.1 t.1 + W p t) ∂P.prod ρ) + 2 * w * d) :
    ∫ p, ∫ t, A y p t ^ 2 ∂(μ.prod ν).tilted (fun t => E₀ p.1 t.1 + W p t) ∂P.prod ρ ≤ 8 * d := by
  obtain ⟨a, ha⟩ : ∃ a : T → ℝ, ∀ x, a x =
    ∫ p, ∫ t, A x p t ^ 2 ∂(μ.prod ν).tilted (fun t => E₀ p.1 t.1 + W p t) ∂P.prod ρ :=
    ⟨_, fun _ => rfl⟩
  simp only [← ha] at hcav ⊢
  have : Nonempty T := ⟨y⟩
  have hbd (x : T) : 0 ≤ a x ∧ a x ≤ (2 * w) ^ 2 := by
    rw [ha]
    exact integral_integral_sq_le_of_abs_le (P := P.prod ρ) (hAb x)
  have hbdd : BddAbove (Set.range a) := ⟨(2 * w) ^ 2, fun _ ⟨x, hx⟩ => hx ▸ (hbd x).2⟩
  have hS : 0 ≤ ⨆ x, a x := (hbd y).1.trans (le_ciSup hbdd y)
  have hprob₀ (ω : Ω) : IsProbabilityMeasure (μ.tilted (E₀ ω)) :=
    isProbabilityMeasure_tilted_of_ae_le
      (he₀.comp (measurable_prodMk_left (x := ω))).aemeasurable (ae_of_all _ (hE₀b ω))
  have hcmp (x : T) : ∫ ω, ∫ a, F x ω a ^ 2 ∂μ.tilted (E₀ ω) ∂P ≤
      Real.exp (2 * w) * ((⨆ x, a x) + 4 * w * d) :=
    (integral_integral_tilted_sq_le_exp_mul_add (ρ := ρ) (ν := ν) he₀ hW (hFm x) (hAm x) hE₀b hWb
      (hFb x) (hAb x) (hdiff x)).trans (mul_le_mul_of_nonneg_left
        (add_le_add_left ((ha x).symm.trans_le (le_ciSup hbdd x)) _) (Real.exp_nonneg _))
  have hstep (x : T) : a x ≤ 1 / 2 * (⨆ x, a x) + 4 * d :=
    le_half_mul_add_of_abs_le hw hd hS hsmall (hcmp x)
      (abs_integral_integral_tilted_prod_mul_le (μ := μ) (ν := ν) (P := P) (ρ := ρ) (E := E₀)
        (f := F x) (h := G x) (γ := B) (W := W) he₀ hprob₀ (hFm x) (hGm x) hBm hW (hFb x) (hGb x)
        hBb hWb (hcenter x) (fun z ξ => by simpa only [hfield] using hcmp (field z ξ))
        (l := (2 * w)⁻¹) (by positivity)) (hcav x)
  refine (le_ciSup hbdd y).trans ((iSup_le_div_of_le_add_mul_add_mul_iSup hbdd
    (θ₁ := 0) (θ₂ := 1 / 2) (c := 4 * d) le_rfl (by norm_num)
    (fun x => by simpa only [zero_mul, add_zero, zero_add, add_comm] using hstep x)).trans_eq ?_)
  ring

end MeasureTheory
