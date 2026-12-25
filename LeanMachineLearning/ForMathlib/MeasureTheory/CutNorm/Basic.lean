/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.DensityOfLe
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The cut norm of a function of two variables

Let `μ` and `ν` be measures on `α` and `β`. The cut norm of a function `f` on `α × β` is the
supremum over all measurable rectangles `A × B` of the norm of the integral of `f` over `A × B`. It
is much weaker than the norm of `L¹`, because the signs of `f` can cancel in a rectangle, but it
still controls the averages of products in which every factor depends on one variable only.

## Main definitions

* `MeasureTheory.cutNorm μ ν f`: the cut norm. The function has values in a normed space.

## Main results

* `norm_setIntegral_prod_le_cutNorm`, `cutNorm_le`, `cutNorm_le_integral_norm`, `cutNorm_add_le`,
  `cutNorm_sub_comm`, `cutNorm_congr_ae`: basic properties.
* `norm_integral_smul_le_cutNorm`: the cut norm bounds `∫ φ(x) ψ(y) f(x, y)` for all measurable
  functions `φ, ψ` with values in `[0, 1]`.
* `norm_integral_prod_le_cutNorm`: the cut norm bounds `∫ f d(μ₀ ⊗ ν₀)` for all measures `μ₀ ≤ μ`
  and `ν₀ ≤ ν`. This is the same statement without densities.
* `norm_integral_smul_le_four_mul_cutNorm`: for functions `φ, ψ` with values in `[-1, 1]` the bound
  is `4 * cutNorm μ ν f`, and `cutNorm_mul_eq_one_fourth` shows that the factor `4` cannot be
  improved.
* `cutNorm_comp_prodMap`: the cut norm does not change under measure preserving maps of the two
  variables. The maps do not have to be injective.
* `cutNorm_coe_unitInterval_sub_le`: two functions with values in `[0, 1]` that agree outside small
  sets of `x` and `y` are close in the cut norm.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Appendix A.1.
* [L. Lovász, B. Szegedy, *Szemerédi's lemma for the analyst*, GAFA 17, 2007].
-/

@[expose] public section

open Set

namespace MeasureTheory

variable {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} {f g : α × β → E}

/-- **The cut norm** of a function `f` of two variables: the supremum over all measurable rectangles
`A × B` of the norm of the integral of `f` over `A × B`. -/
noncomputable def cutNorm (μ : Measure α) (ν : Measure β) (f : α × β → E) : ℝ :=
  ⨆ S : {A : Set α // MeasurableSet A} × {B : Set β // MeasurableSet B},
    ‖∫ z in S.1.val ×ˢ S.2.val, f z ∂μ.prod ν‖

/-- The cut norm is nonnegative. -/
theorem cutNorm_nonneg : 0 ≤ cutNorm μ ν f := Real.iSup_nonneg fun _ => norm_nonneg _

/-- A common bound for the integrals over all rectangles bounds the cut norm. -/
theorem cutNorm_le {c : ℝ} (h : ∀ A B, MeasurableSet A → MeasurableSet B →
    ‖∫ z in A ×ˢ B, f z ∂μ.prod ν‖ ≤ c) : cutNorm μ ν f ≤ c :=
  have : Nonempty ({A : Set α // MeasurableSet A} × {B : Set β // MeasurableSet B}) :=
    ⟨⟨∅, .empty⟩, ⟨∅, .empty⟩⟩
  ciSup_le fun S => h _ _ S.1.property S.2.property

/-- The cut norm bounds the integral over every rectangle. -/
theorem norm_setIntegral_prod_le_cutNorm (hf : Integrable f (μ.prod ν)) {A : Set α} {B : Set β}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ‖∫ z in A ×ˢ B, f z ∂μ.prod ν‖ ≤ cutNorm μ ν f :=
  le_ciSup (f := fun S : {A : Set α // MeasurableSet A} × {B : Set β // MeasurableSet B} =>
    ‖∫ z in S.1.val ×ˢ S.2.val, f z ∂μ.prod ν‖) ⟨∫ z, ‖f z‖ ∂μ.prod ν, by
      rintro _ ⟨S, rfl⟩
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hf.norm (.of_forall fun _ => norm_nonneg _))⟩ (⟨A, hA⟩, ⟨B, hB⟩)

/-- The cut norm is at most the norm of `L¹`. -/
theorem cutNorm_le_integral_norm (hf : Integrable f (μ.prod ν)) :
    cutNorm μ ν f ≤ ∫ z, ‖f z‖ ∂μ.prod ν :=
  cutNorm_le fun _ _ _ _ => (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hf.norm (.of_forall fun _ => norm_nonneg _))

/-- Functions that are equal almost everywhere have the same cut norm. -/
theorem cutNorm_congr_ae (h : f =ᵐ[μ.prod ν] g) : cutNorm μ ν f = cutNorm μ ν g :=
  iSup_congr fun S => by rw [integral_congr_ae (ae_restrict_of_ae h)]

/-- The triangle inequality for the cut norm. -/
theorem cutNorm_add_le (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν)) :
    cutNorm μ ν (f + g) ≤ cutNorm μ ν f + cutNorm μ ν g :=
  cutNorm_le fun A B hA hB => by
    simp only [Pi.add_apply]
    rw [integral_add hf.integrableOn hg.integrableOn]
    exact (norm_add_le _ _).trans (add_le_add (norm_setIntegral_prod_le_cutNorm hf hA hB)
      (norm_setIntegral_prod_le_cutNorm hg hA hB))

/-- The distance in the cut norm is symmetric. -/
theorem cutNorm_sub_comm : cutNorm μ ν (f - g) = cutNorm μ ν (g - f) :=
  iSup_congr fun S => by
    rw [← norm_neg, ← integral_neg]
    simp

/-- The cut norm is homogeneous. -/
theorem cutNorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (c : 𝕜) : cutNorm μ ν (c • f) = ‖c‖ * cutNorm μ ν f := by
  simp only [cutNorm, Pi.smul_apply, integral_smul, norm_smul]
  exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm

/-- The triangle inequality for the distance in the cut norm. -/
theorem cutNorm_sub_le {h : α × β → E} (hf : Integrable f (μ.prod ν))
    (hg : Integrable g (μ.prod ν)) (hh : Integrable h (μ.prod ν)) :
    cutNorm μ ν (f - h) ≤ cutNorm μ ν (f - g) + cutNorm μ ν (g - h) := by
  simpa using cutNorm_add_le (hf.sub hg) (hg.sub hh)

section TestFunctions

/-- Two points of the unit interval have distance at most `1`. -/
theorem _root_.unitInterval.abs_sub_le_one (s t : unitInterval) : |(s : ℝ) - t| ≤ 1 :=
  Real.dist_le_of_mem_Icc_01 s.property t.property

/-- A measurable function with values in `[0, 1]` is integrable for a finite measure. -/
theorem integrable_coe_unitInterval [IsFiniteMeasure μ] {φ : α → unitInterval} (hφ : Measurable φ) :
    Integrable (fun x => (φ x : ℝ)) μ :=
  .of_bound hφ.subtypeVal.aestronglyMeasurable 1 (.of_forall fun x => by
    simpa using unitInterval.abs_sub_le_one (φ x) 0)

/-- The product of an integrable function and two measurable functions of one variable with values
in `[0, 1]` is integrable. -/
theorem Integrable.mul_smul_unitInterval (hf : Integrable f (μ.prod ν)) {φ : α → unitInterval}
    {ψ : β → unitInterval} (hφ : Measurable φ) (hψ : Measurable ψ) :
    Integrable (fun z => ((φ z.1 : ℝ) * ψ z.2) • f z) (μ.prod ν) :=
  hf.bdd_smul 1 (by fun_prop) (.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by exact (φ z.1 * ψ z.2).property.1)]
    exact (φ z.1 * ψ z.2).property.2)

variable [CompleteSpace E]

/-- The cut norm bounds the integrals of `f` against all products `φ(x) ψ(y)` of two measurable
functions with values in `[0, 1]`: such a function is the average of the indicators of the sets
`{φ > s}`. -/
theorem norm_integral_smul_le_cutNorm [SFinite μ] [SFinite ν] (hf : Integrable f (μ.prod ν))
    {φ : α → unitInterval} {ψ : β → unitInterval} (hφ : Measurable φ) (hψ : Measurable ψ) :
    ‖∫ z, ((φ z.1 : ℝ) * ψ z.2) • f z ∂μ.prod ν‖ ≤ cutNorm μ ν f := by
  let D : Set ((unitInterval × unitInterval) × (α × β)) := {q | q.1.1 < φ q.2.1 ∧ q.1.2 < ψ q.2.2}
  have hD : MeasurableSet D :=
    (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))
  have hi : Integrable (D.indicator fun q => f q.2) (volume.prod (μ.prod ν)) :=
    (hf.comp_snd _).indicator hD
  have h1 : ∀ z : α × β, ∫ p : unitInterval × unitInterval, D.indicator (fun q => f q.2) (p, z) =
      ((φ z.1 : ℝ) * ψ z.2) • f z := fun z => by
    have e : ∀ p : unitInterval × unitInterval, D.indicator (fun q => f q.2) (p, z) =
        (Iio (φ z.1) ×ˢ Iio (ψ z.2)).indicator (fun _ => f z) p := fun p => rfl
    simp_rw [e]
    rw [integral_indicator_const _ (measurableSet_Iio.prod measurableSet_Iio),
      Measure.volume_eq_prod, measureReal_prod_prod]
    simp [measureReal_def, ENNReal.toReal_ofReal (unitInterval.nonneg _)]
  have h2 : ∀ p : unitInterval × unitInterval,
      ‖∫ z, D.indicator (fun q => f q.2) (p, z) ∂μ.prod ν‖ ≤ cutNorm μ ν f := fun p => by
    have e : ∀ z : α × β, D.indicator (fun q => f q.2) (p, z) =
        ({x | p.1 < φ x} ×ˢ {y | p.2 < ψ y}).indicator f z := fun z => rfl
    have hA : MeasurableSet {x | p.1 < φ x} := measurableSet_lt measurable_const hφ
    have hB : MeasurableSet {y | p.2 < ψ y} := measurableSet_lt measurable_const hψ
    simp_rw [e]
    rw [integral_indicator (hA.prod hB)]
    exact norm_setIntegral_prod_le_cutNorm hf hA hB
  calc ‖∫ z, ((φ z.1 : ℝ) * ψ z.2) • f z ∂μ.prod ν‖
      = ‖∫ p : unitInterval × unitInterval,
          ∫ z, D.indicator (fun q => f q.2) (p, z) ∂μ.prod ν‖ := by
        rw [integral_integral_swap (f := fun p z => D.indicator (fun q => f q.2) (p, z)) hi]
        simp_rw [h1]
    _ ≤ cutNorm μ ν f * (volume : Measure (unitInterval × unitInterval)).real univ :=
        norm_integral_le_of_norm_le_const (.of_forall h2)
    _ = cutNorm μ ν f := by simp

/-- The cut norm bounds the integrals of `f` with respect to all product measures `μ₀ ⊗ ν₀` with
`μ₀ ≤ μ` and `ν₀ ≤ ν`. -/
theorem norm_integral_prod_le_cutNorm [SigmaFinite μ] [SigmaFinite ν]
    (hf : Integrable f (μ.prod ν)) {μ₀ : Measure α} {ν₀ : Measure β} (hμ : μ₀ ≤ μ) (hν : ν₀ ≤ ν) :
    ‖∫ z, f z ∂μ₀.prod ν₀‖ ≤ cutNorm μ ν f := by
  obtain ⟨φ, hφ, rfl⟩ := exists_measurable_withDensity_eq_of_le hμ
  obtain ⟨ψ, hψ, rfl⟩ := exists_measurable_withDensity_eq_of_le hν
  have e : (μ.withDensity fun x => ENNReal.ofReal (φ x)).prod
      (ν.withDensity fun y => ENNReal.ofReal (ψ y)) =
      (μ.prod ν).withDensity fun z => ENNReal.ofReal (φ z.1 * ψ z.2) := by
    rw [prod_withDensity (by fun_prop) (by fun_prop)]
    simp_rw [ENNReal.ofReal_mul (unitInterval.nonneg _)]
  rw [e, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine le_of_eq_of_le ?_ (norm_integral_smul_le_cutNorm hf hφ hψ)
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _))]

/-- The cut norm bounds the integrals of `f` against all products `φ(x) ψ(y)` of two measurable
functions with values in `[-1, 1]`, up to the factor `4`. -/
theorem norm_integral_smul_le_four_mul_cutNorm [SFinite μ] [SFinite ν]
    (hf : Integrable f (μ.prod ν)) {φ : α → ℝ} {ψ : β → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφ1 : ∀ x, |φ x| ≤ 1) (hψ1 : ∀ y, |ψ y| ≤ 1) :
    ‖∫ z, (φ z.1 * ψ z.2) • f z ∂μ.prod ν‖ ≤ 4 * cutNorm μ ν f := by
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hP : Measurable P := continuous_projIcc.measurable
  have e : ∀ {t : ℝ}, |t| ≤ 1 → t = P t - P (-t) := fun {t} ht => by
    have := abs_le.1 ht
    rcases le_total 0 t with h | h
    · simp only [P, projIcc_of_mem zero_le_one ⟨h, this.2⟩, projIcc_of_le_left _ (neg_nonpos.2 h),
        sub_zero]
    · simp only [P, projIcc_of_mem zero_le_one (x := -t) ⟨by linarith, by linarith⟩,
        projIcc_of_le_left _ h, zero_sub, neg_neg]
  have hp : Measurable fun x => P (φ x) := hP.comp hφ
  have hm : Measurable fun x => P (-φ x) := hP.comp hφ.neg
  have hq : Measurable fun y => P (ψ y) := hP.comp hψ
  have hn : Measurable fun y => P (-ψ y) := hP.comp hψ.neg
  have e2 : ∫ z, (φ z.1 * ψ z.2) • f z ∂μ.prod ν =
      (∫ z, ((P (φ z.1) : ℝ) * P (ψ z.2)) • f z ∂μ.prod ν) -
        (∫ z, ((P (φ z.1) : ℝ) * P (-ψ z.2)) • f z ∂μ.prod ν) -
        ((∫ z, ((P (-φ z.1) : ℝ) * P (ψ z.2)) • f z ∂μ.prod ν) -
        ∫ z, ((P (-φ z.1) : ℝ) * P (-ψ z.2)) • f z ∂μ.prod ν) := by
    rw [← integral_sub (hf.mul_smul_unitInterval hp hq) (hf.mul_smul_unitInterval hp hn),
      ← integral_sub (hf.mul_smul_unitInterval hm hq) (hf.mul_smul_unitInterval hm hn),
      ← integral_sub
        (by exact (hf.mul_smul_unitInterval hp hq).sub (hf.mul_smul_unitInterval hp hn))
        (by exact (hf.mul_smul_unitInterval hm hq).sub (hf.mul_smul_unitInterval hm hn))]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [← sub_smul]
    congr 1
    conv_lhs => rw [e (hφ1 z.1), e (hψ1 z.2)]
    ring
  rw [e2]
  have h1 := norm_integral_smul_le_cutNorm hf hp hq
  have h2 := norm_integral_smul_le_cutNorm hf hp hn
  have h3 := norm_integral_smul_le_cutNorm hf hm hq
  have h4 := norm_integral_smul_le_cutNorm hf hm hn
  refine (norm_sub_le _ _).trans ?_
  have h5 := norm_sub_le (∫ z, ((P (φ z.1) : ℝ) * P (ψ z.2)) • f z ∂μ.prod ν)
    (∫ z, ((P (φ z.1) : ℝ) * P (-ψ z.2)) • f z ∂μ.prod ν)
  have h6 := norm_sub_le (∫ z, ((P (-φ z.1) : ℝ) * P (ψ z.2)) • f z ∂μ.prod ν)
    (∫ z, ((P (-φ z.1) : ℝ) * P (-ψ z.2)) • f z ∂μ.prod ν)
  linarith

/-- The factor `4` in `norm_integral_smul_le_four_mul_cutNorm` cannot be improved. Let `s` and `t`
be functions with values `1` and `-1` and with mean zero. The function `f(x, y) = s(x) t(y)` has the
cut norm `1 / 4`, but its integral against the product `s(x) t(y)` is equal to `1`. -/
theorem cutNorm_mul_eq_one_fourth [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : α → ℝ}
    {t : β → ℝ} (hs : Measurable s) (ht : Measurable t) (hs1 : ∀ x, |s x| = 1)
    (ht1 : ∀ y, |t y| = 1) (hs0 : ∫ x, s x ∂μ = 0) (ht0 : ∫ y, t y ∂ν = 0) :
    ∫ z, (s z.1 * t z.2) * (s z.1 * t z.2) ∂μ.prod ν = 1 ∧
      cutNorm μ ν (fun z => s z.1 * t z.2) = 1 / 4 := by
  have hsi : Integrable s μ := .of_bound hs.aestronglyMeasurable 1 (.of_forall fun x => (hs1 x).le)
  have hti : Integrable t ν := .of_bound ht.aestronglyMeasurable 1 (.of_forall fun y => (ht1 y).le)
  have h1 : ∫ z, (s z.1 * t z.2) * (s z.1 * t z.2) ∂μ.prod ν = 1 := by
    have : ∀ z : α × β, (s z.1 * t z.2) * (s z.1 * t z.2) = 1 := fun z => by
      rw [← abs_mul_abs_self, abs_mul, hs1, ht1, one_mul, one_mul]
    simp [this]
  refine ⟨h1, le_antisymm (cutNorm_le fun A B hA hB => ?_) ?_⟩
  · have h2 := two_mul_norm_setIntegral_le hsi hs0 hA
    have h3 := two_mul_norm_setIntegral_le hti ht0 hB
    simp only [Real.norm_eq_abs, hs1, ht1, integral_const, probReal_univ, smul_eq_mul,
      mul_one] at h2 h3
    rw [setIntegral_prod_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (∫ x in A, s x ∂μ), abs_nonneg (∫ y in B, t y ∂ν)]
  · have h4 := norm_integral_smul_le_four_mul_cutNorm (hsi.mul_prod hti) hs ht
      (fun x => (hs1 x).le) fun y => (ht1 y).le
    simp only [smul_eq_mul] at h4
    rw [h1, norm_one] at h4
    linarith

end TestFunctions

section MeasurePreserving

variable {α' β' : Type*} {mα' : MeasurableSpace α'} {mβ' : MeasurableSpace β'} {μ' : Measure α'}
  {ν' : Measure β'} [CompleteSpace E]

/-- **The cut norm does not change under measure preserving maps** of the two variables. The maps
do not have to be injective. -/
theorem cutNorm_comp_prodMap [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite μ'] [SigmaFinite ν']
    {S : α' → α} {T : β' → β} (hS : MeasurePreserving S μ' μ) (hT : MeasurePreserving T ν' ν)
    (hf : Integrable f (μ.prod ν)) :
    cutNorm μ' ν' (f ∘ Prod.map S T) = cutNorm μ ν f := by
  have hST := hS.prod hT
  refine le_antisymm (cutNorm_le fun A B hA hB => ?_) (cutNorm_le fun A B hA hB => ?_)
  · have e : ∫ z in A ×ˢ B, (f ∘ Prod.map S T) z ∂μ'.prod ν' =
        ∫ z, f z ∂((μ'.restrict A).map S).prod ((ν'.restrict B).map T) := by
      have hle : ((μ'.restrict A).prod (ν'.restrict B)).map (Prod.map S T) ≤ μ.prod ν := by
        rw [Measure.prod_restrict, ← hST.map_eq]
        exact Measure.map_mono Measure.restrict_le_self hST.measurable
      rw [Measure.map_prod_map _ _ hS.measurable hT.measurable,
        integral_map hST.measurable.aemeasurable (hf.aestronglyMeasurable.mono_measure hle),
        Measure.prod_restrict]
      rfl
    rw [e]
    refine norm_integral_prod_le_cutNorm hf ?_ ?_
    · rw [← hS.map_eq]
      exact Measure.map_mono Measure.restrict_le_self hS.measurable
    · rw [← hT.map_eq]
      exact Measure.map_mono Measure.restrict_le_self hT.measurable
  · have e : ∫ z in A ×ˢ B, f z ∂μ.prod ν =
        ∫ z in (S ⁻¹' A) ×ˢ (T ⁻¹' B), (f ∘ Prod.map S T) z ∂μ'.prod ν' := by
      rw [← hST.map_eq, setIntegral_map (hA.prod hB) (by rw [hST.map_eq]; exact hf.1)
        hST.measurable.aemeasurable]
      rfl
    rw [e]
    exact norm_setIntegral_prod_le_cutNorm (hST.integrable_comp_of_integrable hf)
      (hS.measurable hA) (hT.measurable hB)

end MeasurePreserving

/-- The distance in the cut norm between two functions with values in `[0, 1]` that agree at the
points `(x, y)` with `x ∉ s` and `y ∉ t` is at most the sum of the probabilities of `s` and `t`. -/
theorem cutNorm_coe_unitInterval_sub_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F F' : α × β → unitInterval} (hF : Measurable F) (hF' : Measurable F') {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (h : ∀ z, z.1 ∉ s → z.2 ∉ t → F z = F' z) :
    cutNorm μ ν (fun z => (F z : ℝ) - F' z) ≤ μ.real s + ν.real t := by
  have hi := (integrable_coe_unitInterval (μ := μ.prod ν) hF).sub (integrable_coe_unitInterval hF')
  have hj := (integrable_indicator_iff hs).2 (integrable_const (μ := μ) (1 : ℝ)).integrableOn
  have hj' := (integrable_indicator_iff ht).2 (integrable_const (μ := ν) (1 : ℝ)).integrableOn
  refine (cutNorm_le_integral_norm hi).trans ((integral_mono hi.norm
    ((hj.comp_fst ν).add (hj'.comp_snd μ)) fun z => ?_).trans_eq ?_)
  · by_cases h3 : z.1 ∉ s ∧ z.2 ∉ t
    · simp [h3.1, h3.2, h z h3.1 h3.2]
    · refine (unitInterval.abs_sub_le_one _ _).trans ?_
      by_cases h1 : z.1 ∈ s <;> by_cases h2 : z.2 ∈ t <;> simp_all
  · simp only [Pi.add_apply]
    rw [integral_add (hj.comp_fst _) (hj'.comp_snd _), integral_fun_fst, integral_fun_snd]
    simp [integral_indicator_const _ hs, integral_indicator_const _ ht]

end MeasureTheory
