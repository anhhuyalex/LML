/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExpectedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ProductTiltedMarginal
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IteratedBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance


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
* `integral_tilted_comp_of_map_eq`, `integral_integral_tilted_comp_of_map_eq`: reduction of a
  nested tilted average over a product space to a single coordinate.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω Z X Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ξ]

/-- A bounded function has average bounded by the same constant for a probability measure. -/
private theorem abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] {m : Measure α}
    [IsProbabilityMeasure m] {f : α → ℝ} {C : ℝ} (h : ∀ a, |f a| ≤ C) :
    |∫ a, f a ∂m| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := m)
    (ae_of_all _ fun a => (Real.norm_eq_abs _).trans_le (h a))

/-- **The first second moment of (5.62).** Under the tilt of the product by `E` alone (which does
not see `ξ`), the second moment of `h z ξ * f ω x` is at most `H ²` times the second moment of
`f` under the tilt of `E`, when `|h| ≤ H`. -/
theorem integral_integral_tilted_prod_sq_mul_le
    {μ : Measure X} [SFinite μ] {ν : Measure Ξ} [IsProbabilityMeasure ν] {P : Measure Ω}
    [IsFiniteMeasure P] {ρ : Measure Z} [IsProbabilityMeasure ρ] {E f : Ω → X → ℝ}
    {h : Z → Ξ → ℝ} (hE : Measurable fun p : Ω × X => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω)))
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
    have := hprob ω
    exact abs_integral_le_of_abs_le fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hsq (hfb ω x)
  -- pointwise in the environment
  have hpt : ∀ p : Ω × Z, ∫ a : X × Ξ, (h p.2 a.2 * f p.1 a.1) ^ 2
      ∂(μ.prod ν).tilted (fun a => E p.1 a.1) ≤ H ^ 2 * ∫ x, f p.1 x ^ 2 ∂μ.tilted (E p.1) := by
    intro p
    have := hprob p.1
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
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω)))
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
    have := hprob r.1
    rw [hΨ]
    exact abs_integral_le_of_abs_le fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hsq (hdb (r.1, r.2.1) (x, r.2.2))
  -- the inner integral over the product is an iterated integral
  have hin : ∀ p : Ω × Z, ∫ a : X × Ξ, (W p a - γ p.2 a.2) ^ 2
      ∂(μ.prod ν).tilted (fun a => E p.1 a.1) = ∫ ξ, Ψ (p.1, (p.2, ξ)) ∂ν := fun p => by
    have := hprob p.1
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
      have := hprob p.1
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
    (fun p a => by
      rw [abs_mul]; exact mul_le_mul (hhb _ _) (hfb _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hhb p.2 a.2)))
    hl
  have h0 := integral_integral_tilted_prod_mul_eq_zero (μ := μ) (ν := ν) (P := P) (ρ := ρ)
    (E := E) (f := f) (h := h) (γ := γ) hfix
  have h2 := integral_integral_tilted_prod_sq_mul_le (μ := μ) (ν := ν) (P := P) (ρ := ρ)
    hE hprob hf hh hfb hhb
  have h3 := integral_integral_tilted_prod_sub_sq_le (μ := μ) (ν := ν) (P := P) (ρ := ρ)
    hE hprob hγ hW hγb hWb hSb
  rw [h0, sub_zero] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have := mul_le_mul_of_nonneg_left h2 hl.le
  have := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hl.le)
  linarith


section Coordinate

variable {Z₀ Ξ₀ : Type*} [MeasurableSpace Z₀] [MeasurableSpace Ξ₀]

/-- Integrals against a tilted measure along a measurable map: if the energy factors through `T`
and `T` pushes `μ` to `ν`, an observable of `T` has the same average under `μ.tilted (e ∘ T)` as
the observable has under `ν.tilted e`. -/
theorem integral_tilted_comp_of_map_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {T : A → B} (hT : Measurable T) (hmap : μ.map T = ν)
    {e φ : B → ℝ} (he : Measurable e) (hφ : Measurable φ) :
    ∫ a, φ (T a) ∂μ.tilted (e ∘ T) = ∫ b, φ b ∂ν.tilted e := by
  have hm := map_tilted_comp_of_aemeasurable (μ := μ) hT.aemeasurable (e := e)
    (by rw [hmap]; exact he.aemeasurable)
  rw [hmap] at hm
  rw [← hm, integral_map (hT.aemeasurable.mono_ac (tilted_absolutelyContinuous _ _))
    (hm ▸ hφ.aestronglyMeasurable)]

/-- **Reduction of a nested tilted average to coordinates.** If `T_z`, `T_ξ` push `ρ`, `ν` to
`ρ₀`, `ν₀`, then the average over `z` of the `ν.tilted (γ ∘ (T_z z, T_ξ ·))`-average of
`h (T_z z, T_ξ ·)` is the same average computed on the coordinate spaces. -/
theorem integral_integral_tilted_comp_of_map_eq {Z Ξ : Type*} [MeasurableSpace Z]
    [MeasurableSpace Ξ] {ρ : Measure Z} {ν : Measure Ξ} {ρ₀ : Measure Z₀} {ν₀ : Measure Ξ₀}
    {Tz : Z → Z₀} {Tξ : Ξ → Ξ₀} (hTz : Measurable Tz) (hTξ : Measurable Tξ)
    (hρ : ρ.map Tz = ρ₀) (hν : ν.map Tξ = ν₀) {h γ : Z₀ → Ξ₀ → ℝ}
    (hh : Measurable fun p : Z₀ × Ξ₀ => h p.1 p.2) (hγ : Measurable fun p : Z₀ × Ξ₀ => γ p.1 p.2) :
    ∫ z, ∫ ξ, h (Tz z) (Tξ ξ) ∂ν.tilted (fun ξ => γ (Tz z) (Tξ ξ)) ∂ρ =
      ∫ z, ∫ ξ, h z ξ ∂ν₀.tilted (γ z) ∂ρ₀ := by
  have hin : ∀ z, ∫ ξ, h (Tz z) (Tξ ξ) ∂ν.tilted (fun ξ => γ (Tz z) (Tξ ξ)) =
      ∫ ξ, h (Tz z) ξ ∂ν₀.tilted (γ (Tz z)) := fun z =>
    integral_tilted_comp_of_map_eq (e := γ (Tz z)) (φ := h (Tz z)) hTξ hν
      (hγ.comp (measurable_const.prodMk measurable_id))
      (hh.comp (measurable_const.prodMk measurable_id))
  simp_rw [hin]
  have hm : Measurable fun z => ∫ ξ, h z ξ ∂ν₀.tilted (γ z) :=
    measurable_integral_tilted_dep hγ hh
  rw [← hρ, integral_map hTz.aemeasurable (hρ ▸ hm.aestronglyMeasurable)]

end Coordinate

end MeasureTheory
