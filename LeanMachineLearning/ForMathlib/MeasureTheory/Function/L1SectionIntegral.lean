/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpSectionMeasurable

/-!
# Averages of families of `L¹` classes

For a family `a ↦ f' a` of integrable functions on `β`, jointly measurable in `(a, b)`, the
Bochner integral `∫ [f' a] dμ(a)` in the Banach space `L¹(ν)` is the class of the pointwise average
`b ↦ ∫ f' a b dμ(a)`. This file proves the inequality that is needed to pass from a statement about
`L¹(ν)`-valued observables to a statement about families of real observables: the `L¹` norm of the
Bochner integral dominates `∫ |∫ f' a b dμ(a)| dν(b)` (duality with the sign of the average).

## Main declarations

* `MeasureTheory.stronglyMeasurable_toL1_section`: the class of a measurable family of integrable
  sections is a strongly measurable map into `L¹(ν)` when `L¹(ν)` is separable.
* `MeasureTheory.integral_abs_sub_integral_le_norm_sub_integral_toL1`: the bound for a difference
  of two averages; `MeasureTheory.integral_abs_sub_integral_comp_le_norm_sub_integral_toL1`: the
  same with the second average along a map.
* `MeasureTheory.integral_abs_integral_le_norm_integral_toL1`: `∫ |∫ F a b dμ| dν ≤ ‖∫ [F a] dμ‖`.
* `MeasureTheory.integral_abs_inv_mul_integral_le_norm_inv_smul_integral_toL1`: the same with a
  bounded weight and a scalar factor, in the form used for Gibbs ratios.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- **Duality bound for a difference of two averages.** Let `F` be jointly measurable and jointly
integrable for `μ₁ ⊗ ν` and for `μ₂ ⊗ ν`, with integrable sections `F a` and a.e. strongly
measurable classes `a ↦ [F a]`. Then for real weights `c₁, c₂`
`∫ |c₁ ∫ F a b dμ₁(a) - c₂ ∫ F a b dμ₂(a)| dν(b) ≤ ‖c₁ ∫ [F a] dμ₁ - c₂ ∫ [F a] dμ₂‖` in `L¹(ν)`.
The proof pairs the Bochner integrals with the sign of the pointwise difference, a contraction
`L¹(ν) → ℝ`, and applies Fubini to each average. -/
theorem integral_abs_sub_integral_le_norm_sub_integral_toL1 {μ₁ μ₂ : Measure α} [SFinite μ₁]
    [SFinite μ₂] [SFinite ν] {F : α → β → ℝ} (hFm : Measurable (Function.uncurry F))
    (hF₁ : Integrable (Function.uncurry F) (μ₁.prod ν))
    (hF₂ : Integrable (Function.uncurry F) (μ₂.prod ν)) (hFa : ∀ a, Integrable (F a) ν)
    (hG₁ : AEStronglyMeasurable (fun a => (hFa a).toL1 (F a)) μ₁)
    (hG₂ : AEStronglyMeasurable (fun a => (hFa a).toL1 (F a)) μ₂) (c₁ c₂ : ℝ) :
    ∫ b, |c₁ * ∫ a, F a b ∂μ₁ - c₂ * ∫ a, F a b ∂μ₂| ∂ν ≤
      ‖c₁ • ∫ a, (hFa a).toL1 (F a) ∂μ₁ - c₂ • ∫ a, (hFa a).toL1 (F a) ∂μ₂‖ := by
  set h : β → ℝ := fun b => c₁ * ∫ a, F a b ∂μ₁ - c₂ * ∫ a, F a b ∂μ₂ with hh
  have hhm : Measurable h :=
    (measurable_const.mul hFm.stronglyMeasurable.integral_prod_left'.measurable).sub
      (measurable_const.mul hFm.stronglyMeasurable.integral_prod_left'.measurable)
  set g : β → ℝ := fun b => if 0 ≤ h b then 1 else -1 with hg
  have hgm : Measurable g := Measurable.ite (measurableSet_le measurable_const hhm)
    measurable_const measurable_const
  have hgb : ∀ b, |g b| ≤ 1 := fun b => by
    by_cases hb : 0 ≤ h b <;> simp [hg, hb]
  have hint : ∀ u : Lp ℝ 1 ν, Integrable (fun b => u b * g b) ν := fun u =>
    (L1.integrable_coeFn u).mul_bdd hgm.aestronglyMeasurable (ae_of_all _ fun b => by
      simpa using hgb b)
  have hbd : ∀ u : Lp ℝ 1 ν, ‖∫ b, u b * g b ∂ν‖ ≤ 1 * ‖u‖ := fun u => by
    rw [one_mul, L1.norm_eq_integral_norm]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => norm_nonneg _) (L1.integrable_coeFn u).norm (ae_of_all _ fun b => ?_))
    simp only [norm_mul]
    calc ‖u b‖ * ‖g b‖ ≤ ‖u b‖ * 1 :=
          mul_le_mul_of_nonneg_left (by simpa using hgb b) (norm_nonneg _)
      _ = _ := mul_one _
  let Φ : Lp ℝ 1 ν →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun u => ∫ b, u b * g b ∂ν
      map_add' := fun u v => by
        rw [← integral_add (hint u) (hint v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with b hb
        rw [hb, Pi.add_apply, add_mul]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with b hb
        simp [hb, mul_assoc] } 1 hbd
  have hΦ : ∀ u, Φ u = ∫ b, u b * g b ∂ν := fun u => rfl
  have key : ∀ (μ' : Measure α) [SFinite μ'], Integrable (Function.uncurry F) (μ'.prod ν) →
      AEStronglyMeasurable (fun a => (hFa a).toL1 (F a)) μ' →
      ∫ b, (∫ a, F a b ∂μ') * g b ∂ν = Φ (∫ a, (hFa a).toL1 (F a) ∂μ') := by
    intro μ' _ hF hG
    have hGint : Integrable (fun a => (hFa a).toL1 (F a)) μ' := by
      refine (integrable_norm_iff hG).1 ?_
      refine (hF.norm.integral_prod_left).congr (ae_of_all _ fun a => ?_)
      simp only [Function.uncurry_apply_pair]
      exact (L1.norm_of_fun_eq_integral_norm (hFa a)).symm
    have h2 : ∀ a, Φ ((hFa a).toL1 (F a)) = ∫ b, F a b * g b ∂ν := fun a => by
      rw [hΦ]
      refine integral_congr_ae ?_
      filter_upwards [(hFa a).coeFn_toL1] with b hb
      rw [hb]
    have hFg : Integrable (Function.uncurry fun a b => F a b * g b) (μ'.prod ν) :=
      hF.mul_bdd (hgm.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun z => by
        simpa using hgb z.2)
    calc ∫ b, (∫ a, F a b ∂μ') * g b ∂ν = ∫ b, ∫ a, F a b * g b ∂μ' ∂ν := by
          simp_rw [integral_mul_const]
      _ = ∫ a, ∫ b, F a b * g b ∂ν ∂μ' := (integral_integral_swap hFg).symm
      _ = ∫ a, Φ ((hFa a).toL1 (F a)) ∂μ' := by simp_rw [h2]
      _ = Φ (∫ a, (hFa a).toL1 (F a) ∂μ') := Φ.integral_comp_comm hGint
  have hI : ∀ (μ' : Measure α) [SFinite μ'], Integrable (Function.uncurry F) (μ'.prod ν) →
      Integrable (fun b => (∫ a, F a b ∂μ') * g b) ν := fun μ' _ hF =>
    hF.integral_prod_right.mul_bdd hgm.aestronglyMeasurable (ae_of_all _ fun b => by
      simpa using hgb b)
  have h4 : ∀ b, h b * g b = |h b| := fun b => by
    by_cases hb : 0 ≤ h b
    · have hg1 : g b = 1 := by simp [hg, hb]
      rw [hg1, mul_one]; exact (abs_of_nonneg hb).symm
    · have hg1 : g b = -1 := by simp [hg, hb]
      rw [hg1, mul_neg_one, abs_of_neg (not_le.1 hb)]
  calc ∫ b, |h b| ∂ν = ∫ b, (c₁ * ((∫ a, F a b ∂μ₁) * g b) -
          c₂ * ((∫ a, F a b ∂μ₂) * g b)) ∂ν := by
        simp_rw [← h4, hh]; congr 1; funext b; ring
    _ = c₁ * ∫ b, (∫ a, F a b ∂μ₁) * g b ∂ν - c₂ * ∫ b, (∫ a, F a b ∂μ₂) * g b ∂ν := by
        rw [integral_sub ((hI μ₁ hF₁).const_mul c₁) ((hI μ₂ hF₂).const_mul c₂),
          integral_const_mul, integral_const_mul]
    _ = Φ (c₁ • ∫ a, (hFa a).toL1 (F a) ∂μ₁ - c₂ • ∫ a, (hFa a).toL1 (F a) ∂μ₂) := by
        rw [key μ₁ hF₁ hG₁, key μ₂ hF₂ hG₂, map_sub, map_smul, map_smul, smul_eq_mul,
          smul_eq_mul]
    _ ≤ |Φ (c₁ • ∫ a, (hFa a).toL1 (F a) ∂μ₁ - c₂ • ∫ a, (hFa a).toL1 (F a) ∂μ₂)| :=
        le_abs_self _
    _ ≤ _ := by
        have := hbd (c₁ • ∫ a, (hFa a).toL1 (F a) ∂μ₁ - c₂ • ∫ a, (hFa a).toL1 (F a) ∂μ₂)
        rw [one_mul, ← Real.norm_eq_abs] at *
        exact this

/-- **Duality bound.** For `F` jointly measurable and jointly integrable with integrable sections
`F a`, the `L¹(ν)` norm of the Bochner integral `∫ [F a] dμ(a)` is at least
`∫ |∫ F a b dμ(a)| dν(b)`: the case `μ₂ = 0`, `c₁ = 1` of
`integral_abs_sub_integral_le_norm_sub_integral_toL1`. -/
theorem integral_abs_integral_le_norm_integral_toL1 [SFinite μ] [SFinite ν] {F : α → β → ℝ}
    (hFm : Measurable (Function.uncurry F)) (hF : Integrable (Function.uncurry F) (μ.prod ν))
    (hFa : ∀ a, Integrable (F a) ν)
    (hG : AEStronglyMeasurable (fun a => (hFa a).toL1 (F a)) μ) :
    ∫ b, |∫ a, F a b ∂μ| ∂ν ≤ ‖∫ a, (hFa a).toL1 (F a) ∂μ‖ := by
  have h := integral_abs_sub_integral_le_norm_sub_integral_toL1 (μ₂ := 0) hFm hF
    (by simp) hFa hG (aestronglyMeasurable_zero_measure _) 1 0
  simpa using h

/-- **Duality bound for a difference of two averages, the second along a map.** The form of
`integral_abs_sub_integral_le_norm_sub_integral_toL1` for a bounded function `F` and finite
measures, in which the second average is that of `F ∘ g` for a measurable map `g`. -/
theorem integral_abs_sub_integral_comp_le_norm_sub_integral_toL1 {Z : Type*} [MeasurableSpace Z]
    [IsFiniteMeasure μ] {κ : Measure Z} [IsFiniteMeasure κ] [IsFiniteMeasure ν] {g : Z → α}
    (hg : Measurable g) {F : α → β → ℝ} (hFm : Measurable (Function.uncurry F)) {C : ℝ}
    (hFC : ∀ a b, |F a b| ≤ C) (hFa : ∀ a, Integrable (F a) ν)
    (hG : StronglyMeasurable fun a => (hFa a).toL1 (F a)) (c₁ c₂ : ℝ) :
    ∫ b, |c₁ * ∫ a, F a b ∂μ - c₂ * ∫ z, F (g z) b ∂κ| ∂ν ≤
      ‖c₁ • ∫ a, (hFa a).toL1 (F a) ∂μ - c₂ • ∫ z, (hFa (g z)).toL1 (F (g z)) ∂κ‖ := by
  have hi (ρ : Measure α) [IsFiniteMeasure ρ] : Integrable (Function.uncurry F) (ρ.prod ν) :=
    Integrable.of_bound hFm.aestronglyMeasurable C
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hFC z.1 z.2))
  have h := integral_abs_sub_integral_le_norm_sub_integral_toL1 (μ₂ := κ.map g) hFm (hi μ) (hi _)
    hFa hG.aestronglyMeasurable hG.aestronglyMeasurable c₁ c₂
  rw [integral_map hg.aemeasurable hG.aestronglyMeasurable] at h
  simpa only [fun b => integral_map (φ := g) (f := fun a => F a b) (μ := κ) hg.aemeasurable
    (hFm.comp measurable_prodMk_right).aestronglyMeasurable] using h

/-- **The `L¹` class of a measurable family of integrable sections is strongly measurable** in the
parameter, when `L¹(ν)` is separable (for instance when `ν` is countably generated). -/
theorem stronglyMeasurable_toL1_section [SFinite ν] [TopologicalSpace.SeparableSpace (Lp ℝ 1 ν)]
    {F : α × β → ℝ} (hF : Measurable F) (hint : ∀ a, Integrable (fun b => F (a, b)) ν) :
    StronglyMeasurable fun a => (hint a).toL1 (fun b => F (a, b)) := by
  let : MeasurableSpace (Lp ℝ 1 ν) := borel _
  have : BorelSpace (Lp ℝ 1 ν) := ⟨rfl⟩
  have : SecondCountableTopology (Lp ℝ 1 ν) := UniformSpace.secondCountable_of_separable _
  exact (measurable_toLp_section (p := 1) one_ne_zero ENNReal.one_ne_top hF
    fun a => memLp_one_iff_integrable.2 (hint a)).stronglyMeasurable

/-- **The `L¹` norm of an averaged family of `L¹` classes dominates the average, pointwise in the
second variable.** For a jointly measurable and jointly integrable `f' a b` whose sections
`f' a` are integrable, a bounded measurable weight `w` and any constant `c`,
`∫ |c⁻¹ ∫ w a f' a b dμ(a)| dν(b) ≤ ‖c⁻¹ • ∫ w a • [f' a] dμ(a)‖` in `L¹(ν)` (in fact with
equality; only this direction is needed). -/
theorem integral_abs_inv_mul_integral_le_norm_inv_smul_integral_toL1 [SFinite μ] [SFinite ν]
    {f' : α → β → ℝ} (hfm : Measurable (Function.uncurry f'))
    (hf : Integrable (Function.uncurry f') (μ.prod ν)) (hfa : ∀ a, Integrable (f' a) ν)
    (hG : AEStronglyMeasurable (fun a => (hfa a).toL1 (f' a)) μ) {w : α → ℝ} (hw : Measurable w)
    {C : ℝ} (hwb : ∀ a, |w a| ≤ C) (c : ℝ) :
    ∫ b, |c⁻¹ * ∫ a, w a * f' a b ∂μ| ∂ν ≤ ‖c⁻¹ • ∫ a, w a • (hfa a).toL1 (f' a) ∂μ‖ := by
  have hFa : ∀ a, Integrable (fun b => w a * f' a b) ν := fun a => (hfa a).const_mul (w a)
  have hFm : Measurable (Function.uncurry fun a b => w a * f' a b) :=
    (hw.comp measurable_fst).mul hfm
  have hF : Integrable (Function.uncurry fun a b => w a * f' a b) (μ.prod ν) :=
    hf.bdd_mul (hw.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z => by
      simpa using hwb z.1)
  have hG' : AEStronglyMeasurable (fun a => (hFa a).toL1 (fun b => w a * f' a b)) μ :=
    hw.aestronglyMeasurable.smul hG
  have h := integral_abs_integral_le_norm_integral_toL1 hFm hF hFa hG'
  calc ∫ b, |c⁻¹ * ∫ a, w a * f' a b ∂μ| ∂ν = |c⁻¹| * ∫ b, |∫ a, w a * f' a b ∂μ| ∂ν := by
        simp_rw [abs_mul]; rw [integral_const_mul]
    _ ≤ |c⁻¹| * ‖∫ a, (hFa a).toL1 (fun b => w a * f' a b) ∂μ‖ :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by
        rw [norm_smul, Real.norm_eq_abs]
        rfl

end MeasureTheory
