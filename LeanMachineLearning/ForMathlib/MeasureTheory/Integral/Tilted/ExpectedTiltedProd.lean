/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ExpectedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
public import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.Absorption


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
  have hsq : ∀ {a b : ℝ}, |a| ≤ b → a ^ 2 ≤ b ^ 2 := fun {a b} hab => by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hmf2 : Measurable fun p : Ω × X => f p.1 p.2 ^ 2 := hf.pow_const 2
  have haa : Measurable fun ω => ∫ x, f ω x ^ 2 ∂μ.tilted (E ω) :=
    measurable_integral_tilted_dep hE hmf2
  have haab : ∀ ω, |∫ x, f ω x ^ 2 ∂μ.tilted (E ω)| ≤ F ^ 2 := fun ω => by
    simpa only [Real.norm_eq_abs] using norm_integral_tilted_le_of_forall_norm_le
      (Y := fun x => f ω x ^ 2) (sq_nonneg F) fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq (hfb ω x)
  -- pointwise in the environment
  have hpt : ∀ p : Ω × Z, ∫ a : X × Ξ, (h p.2 a.2 * f p.1 a.1) ^ 2
      ∂(μ.prod ν).tilted (fun a => E p.1 a.1) ≤ H ^ 2 * ∫ x, f p.1 x ^ 2 ∂μ.tilted (E p.1) := by
    intro p
    rw [tilted_prod_comp_fst μ ν (E p.1)]
    have hfm : Measurable fun x => f p.1 x := hf.comp (measurable_const.prodMk measurable_id)
    have hhm : Measurable fun ξ => h p.2 ξ := hh.comp (measurable_const.prodMk measurable_id)
    have hfa : Measurable fun a : X × Ξ => f p.1 a.1 := hfm.comp measurable_fst
    have hha : Measurable fun a : X × Ξ => h p.2 a.2 := hhm.comp measurable_snd
    have hint : Integrable (fun a : X × Ξ => H ^ 2 * f p.1 a.1 ^ 2)
        ((μ.tilted (E p.1)).prod ν) :=
      integrable_of_measurable_bound (M := H ^ 2 * F ^ 2) ((hfa.pow_const 2).const_mul _)
        fun a => by
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hsq (hfb _ _)) (sq_nonneg _)
    have hint' : Integrable (fun a : X × Ξ => (h p.2 a.2 * f p.1 a.1) ^ 2)
        ((μ.tilted (E p.1)).prod ν) :=
      integrable_of_measurable_bound (M := H ^ 2 * F ^ 2) ((hha.mul hfa).pow_const 2)
        fun a => by
          rw [abs_of_nonneg (sq_nonneg _), mul_pow]
          exact mul_le_mul (hsq (hhb _ _)) (hsq (hfb _ _)) (sq_nonneg _) (sq_nonneg _)
    calc ∫ a : X × Ξ, (h p.2 a.2 * f p.1 a.1) ^ 2 ∂(μ.tilted (E p.1)).prod ν
        ≤ ∫ a : X × Ξ, H ^ 2 * f p.1 a.1 ^ 2 ∂(μ.tilted (E p.1)).prod ν :=
          integral_mono hint' hint fun a => by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (hsq (hhb _ _)) (sq_nonneg _)
      _ = H ^ 2 * ∫ x, f p.1 x ^ 2 ∂μ.tilted (E p.1) := by
          rw [integral_const_mul]
          congr 1
          exact integral_prod_fun_fst_of_isProbabilityMeasure (μ.tilted (E p.1)) ν
            fun x => f p.1 x ^ 2
  have hrhs : Integrable (fun p : Ω × Z => H ^ 2 * ∫ x, f p.1 x ^ 2 ∂μ.tilted (E p.1))
      (P.prod ρ) :=
    integrable_of_measurable_bound (M := H ^ 2 * F ^ 2)
      ((haa.comp measurable_fst).const_mul _) fun p => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg H)]
        exact mul_le_mul_of_nonneg_left (haab p.1) (sq_nonneg _)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun p =>
    integral_nonneg fun a => sq_nonneg _) hrhs (Filter.Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_const_mul]
  congr 1
  exact integral_prod_fun_fst_of_isProbabilityMeasure P ρ fun ω => ∫ x, f ω x ^ 2 ∂μ.tilted (E ω)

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
      ∂(μ.prod ν).tilted (fun a => E p.1 a.1) ∂P.prod ρ ≤ Sb := by
  have hsq : ∀ {a b : ℝ}, |a| ≤ b → a ^ 2 ≤ b ^ 2 := fun {a b} hab => by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hdb : ∀ p a, |W p a - γ p.2 a.2| ≤ 2 * w := fun p a =>
    (abs_sub _ _).trans ((add_le_add (hWb p a) (hγb _ _)).trans_eq (by ring))
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Ω × (Z × Ξ) → ℝ, ∀ r, Ψ r =
      ∫ x, (W (r.1, r.2.1) (x, r.2.2) - γ r.2.1 r.2.2) ^ 2 ∂μ.tilted (E r.1) :=
    ⟨_, fun _ => rfl⟩
  have hΨm : Measurable Ψ := by
    have hE' : Measurable fun p : (Ω × (Z × Ξ)) × X => E p.1.1 p.2 :=
      hE.comp (f := fun p : (Ω × (Z × Ξ)) × X => (p.1.1, p.2)) (by fun_prop)
    have hY : Measurable fun p : (Ω × (Z × Ξ)) × X =>
        (W (p.1.1, p.1.2.1) (p.2, p.1.2.2) - γ p.1.2.1 p.1.2.2) ^ 2 := by
      refine Measurable.pow_const (Measurable.sub ?_ ?_) 2
      · exact hW.comp (f := fun p : (Ω × (Z × Ξ)) × X => ((p.1.1, p.1.2.1), (p.2, p.1.2.2)))
          (by fun_prop)
      · exact hγ.comp (f := fun p : (Ω × (Z × Ξ)) × X => (p.1.2.1, p.1.2.2)) (by fun_prop)
    have := measurable_integral_tilted_dep (μ := μ) (e := fun (r : Ω × (Z × Ξ)) x => E r.1 x)
      (Y := fun (r : Ω × (Z × Ξ)) x => (W (r.1, r.2.1) (x, r.2.2) - γ r.2.1 r.2.2) ^ 2) hE' hY
    rw [funext hΨ]
    exact this
  have hΨ0 : ∀ r, 0 ≤ Ψ r := fun r => by rw [hΨ]; exact integral_nonneg fun _ => sq_nonneg _
  have hΨb : ∀ r, |Ψ r| ≤ (2 * w) ^ 2 := fun r => by
    rw [hΨ]
    simpa only [Real.norm_eq_abs] using norm_integral_tilted_le_of_forall_norm_le
      (Y := fun x => (W (r.1, r.2.1) (x, r.2.2) - γ r.2.1 r.2.2) ^ 2) (sq_nonneg (2 * w))
      fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsq (hdb (r.1, r.2.1) (x, r.2.2))
  -- the inner integral over the product is an iterated integral
  have hin : ∀ p : Ω × Z, ∫ a : X × Ξ, (W p a - γ p.2 a.2) ^ 2
      ∂(μ.prod ν).tilted (fun a => E p.1 a.1) = ∫ ξ, Ψ (p.1, (p.2, ξ)) ∂ν := fun p => by
    rw [tilted_prod_comp_fst μ ν (E p.1)]
    have hm : Measurable fun a : X × Ξ => (W p a - γ p.2 a.2) ^ 2 :=
      ((hW.comp (f := fun a : X × Ξ => (p, a)) (by fun_prop)).sub
        (hγ.comp (f := fun a : X × Ξ => (p.2, a.2)) (by fun_prop))).pow_const 2
    have hint : Integrable (fun a : X × Ξ => (W p a - γ p.2 a.2) ^ 2)
        ((μ.tilted (E p.1)).prod ν) :=
      integrable_of_measurable_bound (M := (2 * w) ^ 2) hm fun a => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact hsq (hdb p a)
    refine (integral_prod_symm (fun a : X × Ξ => (W p a - γ p.2 a.2) ^ 2) hint).trans ?_
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    exact (hΨ (p.1, (p.2, ξ))).symm
  simp_rw [hin]
  have hint3 : Integrable (fun q : (Ω × Z) × Ξ => Ψ (q.1.1, (q.1.2, q.2)))
      ((P.prod ρ).prod ν) :=
    integrable_of_measurable_bound (M := (2 * w) ^ 2)
      (hΨm.comp (f := fun q : (Ω × Z) × Ξ => (q.1.1, (q.1.2, q.2))) (by fun_prop))
      fun q => hΨb _
  have hint2 : Integrable Ψ (P.prod (ρ.prod ν)) :=
    integrable_of_measurable_bound (M := (2 * w) ^ 2) hΨm hΨb
  have e1 : ∫ q : (Ω × Z) × Ξ, Ψ (q.1.1, (q.1.2, q.2)) ∂((P.prod ρ).prod ν) =
      ∫ y, Ψ y ∂(P.prod (ρ.prod ν)) :=
    (measurePreserving_prodAssoc P ρ ν).integral_comp' (g := Ψ)
  rw [← integral_prod (f := fun q : (Ω × Z) × Ξ => Ψ (q.1.1, (q.1.2, q.2))) hint3, e1,
    integral_prod_symm _ hint2]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun s =>
    integral_nonneg fun ω => hΨ0 _) (integrable_const Sb) (Filter.Eventually.of_forall
    fun s => ?_)).trans_eq (by simp)
  have := hSb s.1 s.2
  simpa only [hΨ] using this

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
    rw [← Measure.tilted_prod_tilted]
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
    (y : T) :
    let E (p : Ω × Z) (t : X × Ξ) := E₀ p.1 t.1 + W p t
    let a (x : T) := ∫ p, ∫ t, (A x p t) ^ 2 ∂(μ.prod ν).tilted (E p) ∂P.prod ρ
    (∀ x, a x ≤ (∫ p, ∫ t, G x p.2 t.2 * F x p.1 t.1
      ∂(μ.prod ν).tilted (E p) ∂P.prod ρ) + 2 * w * d) →
    a y ≤ 8 * d := by
  intro E a hcav
  let : Nonempty T := ⟨y⟩
  let b (x : T) := ∫ z, ∫ ξ, (F x z ξ) ^ 2 ∂μ.tilted (E₀ z) ∂P
  have hp : Measurable (fun p : (Ω × Z) × (X × Ξ) => (p.1.1, p.2.1)) :=
    measurable_fst.fst.prodMk measurable_snd.fst
  have hEm₀ := he₀.comp hp
  have hEm : Measurable (Function.uncurry E) := hEm₀.add hW
  have hprob₀ (z) : IsProbabilityMeasure (μ.tilted (E₀ z)) :=
    isProbabilityMeasure_tilted_of_ae_le
      (he₀.comp (measurable_const.prodMk measurable_id)).aemeasurable (ae_of_all _ (hE₀b z))
  have hEbound (p t) : E p t ≤ Ebound p.1 + w :=
    add_le_add (hE₀b p.1 t.1) ((le_abs_self _).trans (hWb p t))
  have hprob (p) : IsProbabilityMeasure ((μ.prod ν).tilted (E p)) :=
    isProbabilityMeasure_tilted_of_ae_le
      (hEm.comp (measurable_const.prodMk measurable_id)).aemeasurable (ae_of_all _ (hEbound p))
  have hbd (x : T) : 0 ≤ a x ∧ a x ≤ (2 * w) ^ 2 := by
    let (p : Ω × Z) : IsProbabilityMeasure ((μ.prod ν).tilted (E p)) := hprob p
    exact integral_integral_sq_le_of_abs_le (P := P.prod ρ) (hAb x)
  let S := ⨆ x, a x
  have hbdd : BddAbove (Set.range a) := ⟨(2 * w) ^ 2, fun _ ⟨x, hx⟩ => hx ▸ (hbd x).2⟩
  have haS (x : T) : a x ≤ S := le_ciSup hbdd x
  have hS : 0 ≤ S := (hbd y).1.trans (haS y)
  have hw1 : w ≤ 1 := by
    have he : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right he hw.le]
  let C := Real.exp (2 * w) * (S + 4 * w * d)
  have hcmp (x : T) : b x ≤ C := by
    let J (p : Ω × Z) (t : X × Ξ) := (F x p.1 t.1) ^ 2
    have hJ : Measurable (Function.uncurry J) := ((hFm x).comp hp).pow_const 2
    have hJb (p t) : J p t ≤ (2 * w) ^ 2 := by
      simpa only [J, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hFb x p.1 t.1) 2
    have h₁ := integral_integral_tilted_le_exp_mul_of_abs_sub_le (μ := μ.prod ν)
      (P := P.prod ρ) (E₀ := E) (E₁ := fun p t => E₀ p.1 t.1)
      hEm hEm₀ (B := fun p => Ebound p.1 + w) hEbound
      (C := w) (fun p t => by
        simpa only [E, sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg] using hWb p t)
      hJ (fun _ _ => sq_nonneg _) hJb
    have hfirst :
        (∫ p : Ω × Z, ∫ t, J p t ∂(μ.prod ν).tilted (fun t => E₀ p.1 t.1) ∂P.prod ρ) = b x := by
      have hin (p : Ω × Z) :
          (∫ t, J p t ∂(μ.prod ν).tilted (fun t => E₀ p.1 t.1)) =
            ∫ a, (F x p.1 a) ^ 2 ∂μ.tilted (E₀ p.1) := by
        rw [tilted_prod_comp_fst]
        exact integral_prod_fun_fst_of_isProbabilityMeasure (μ.tilted (E₀ p.1)) ν
          (fun a : X => (F x p.1 a) ^ 2)
      simp_rw [hin]
      exact integral_prod_fun_fst_of_isProbabilityMeasure P ρ
        (fun z : Ω => ∫ a, (F x z a) ^ 2 ∂μ.tilted (E₀ z))
    have h₂ := integral_integral_tilted_sq_le_add_of_abs_sub_le hEm hprob
      (P := P.prod ρ) ((hFm x).comp hp) (hAm x)
      (fun p t => hFb x p.1 t.1) (hAb x) (hdiff x)
    change (∫ p, ∫ t, J p t ∂(μ.prod ν).tilted (E p) ∂P.prod ρ) ≤
      a x + (2 * w + 2 * w) * d at h₂
    rw [hfirst] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans (by linarith [haS x]))
      (Real.exp_nonneg _))
  have hstep (x : T) : a x ≤ (1 / 2 : ℝ) * S + 4 * d := by
    have hcross := abs_integral_integral_tilted_prod_mul_le
      (μ := μ) (ν := ν) (P := P) (ρ := ρ) (E := E₀) (f := F x) (h := G x) (γ := B)
      (W := W) he₀ hprob₀ (hFm x) (hGm x) hBm hW (hFb x) (hGb x) hBb hWb (hcenter x)
      (Sb := C) (fun z ξ => by simpa only [hfield] using hcmp (field z ξ))
      (l := (2 * w)⁻¹) (inv_pos.mpr (mul_pos (by norm_num) hw))
    have hrec : (2 * w)⁻¹ * (2 * w) ^ 2 = 2 * w := by
      field_simp
    have hcross' : |∫ p, ∫ t, G x p.2 t.2 * F x p.1 t.1
        ∂(μ.prod ν).tilted (E p) ∂P.prod ρ| ≤ 2 * Real.exp 4 * w * (S + 4 * w * d) := by
      have he : Real.exp (2 * w) * Real.exp (2 * w) ≤ Real.exp 4 := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hbc : b x ≤ C := hcmp x
      calc
        _ ≤ Real.exp (2 * w) * ((2 * w * b x + 2 * w * C) / 2) := by
          simpa only [E, b, ← mul_assoc, hrec, inv_inv] using hcross
        _ ≤ Real.exp (2 * w) * (2 * w * C) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          linarith [mul_le_mul_of_nonneg_left hbc (show 0 ≤ 2 * w by positivity)]
        _ = 2 * w * (S + 4 * w * d) * (Real.exp (2 * w) * Real.exp (2 * w)) := by
          dsimp [C]; ring
        _ ≤ _ := by
          calc
            _ ≤ 2 * w * (S + 4 * w * d) * Real.exp 4 :=
              mul_le_mul_of_nonneg_left he (by positivity)
            _ = _ := by ring
    have hnonneg : 0 ≤ S + 4 * w * d := by positivity
    have hsmall' : 2 * Real.exp 4 * w ≤ 1 / 2 := by linarith
    calc
      a x ≤ 2 * Real.exp 4 * w * (S + 4 * w * d) + 2 * w * d :=
        (hcav x).trans (add_le_add ((le_abs_self _).trans hcross') le_rfl)
      _ ≤ (1 / 2 : ℝ) * (S + 4 * w * d) + 2 * w * d :=
        add_le_add (mul_le_mul_of_nonneg_right hsmall' hnonneg) le_rfl
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hw1 hd]
  have hSbound : S ≤ 8 * d := by
    have hh := iSup_le_div_of_le_add_mul_add_mul_iSup hbdd
      (θ₁ := 0) (θ₂ := 1 / 2) (c := 4 * d) le_rfl (by norm_num)
      (fun x => by simpa only [S, zero_mul, add_zero, zero_add, add_comm] using hstep x)
    exact hh.trans_eq (by ring)
  exact (haS y).trans hSbound

end MeasureTheory
